"""
============================================================
 Read OTP — standalone single-file app (Python / Flask)
 API: https://mailgen.shop (public, no key needed)
 শুধু এই একটা ফাইল run করলেই চলবে।

 Install :  pip install flask requests
 Run     :  python otp_page.py          (http://localhost:5000)
 Prod    :  SECRET_KEY=xxxx gunicorn -w 2 -b 0.0.0.0:8000 otp_page:app
============================================================
"""
import hashlib
import hmac
import html as _html
import json
import os
import re
import secrets
import struct
import tempfile
import time
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from concurrent.futures import ThreadPoolExecutor, as_completed
from urllib.parse import unquote_plus

import requests
from flask import Flask, Response, request, session

MAILGEN_BASE = 'https://mailgen.shop'
RATE_PER_MIN = 30  # per-IP per minute

# ─── dongvanfb API (Hotmail/Outlook এর জন্য ব্যবহৃত — Telegram বটের OTP বাটনের মতোই) ───
DONGVAN_API_KEY = 'IDWUvRc5bPx4IdpmyfoKnzkdl'
DONGVAN_MESSAGES_URL = 'https://tools.dongvanfb.net/api/get_messages_oauth2'
DONGVAN_CODE_URL = 'https://tools.dongvanfb.net/api/graph_code'

BD_TZ = timezone(timedelta(hours=6))  # Bangladesh time (UTC+6)


def bd_time(v) -> str:
    """Convert an API date (ISO-8601 / RFC-2822 / unix timestamp, treated as UTC if no zone) to BD time, 12-hour AM/PM."""
    raw = str(v or '').strip()
    if not raw:
        return ''
    dt = None
    try:
        if re.fullmatch(r'\d{10,13}(\.\d+)?', raw):
            n = float(raw)
            dt = datetime.fromtimestamp(n / 1000 if n > 1e11 else n, tz=timezone.utc)
        else:
            iso = raw.replace('Z', '+00:00').replace('z', '+00:00')
            iso = re.sub(r'(\.\d{6})\d+', r'\1', iso)          # trim >6 fractional digits
            iso = re.sub(r'\s*UTC$', '+00:00', iso, flags=re.I)
            try:
                dt = datetime.fromisoformat(iso)
            except ValueError:
                dt = parsedate_to_datetime(raw)                  # e.g. "Fri, 06 Nov 2026 10:15:00 +0000"
    except Exception:
        return raw
    if dt is None:
        return raw
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    t = dt.astimezone(BD_TZ)
    hour = t.hour % 12 or 12
    return '%d %s %d, %d:%02d %s' % (t.day, t.strftime('%b'), t.year, hour, t.minute, 'AM' if t.hour < 12 else 'PM')


BULK_MAX_LINES = 1000   # max accounts processed in one bulk read
BULK_WORKERS = 12       # parallel requests to the upstream API


# ─── secret key (needed for Flask session / CSRF) ───
def _load_secret() -> str:
    env = os.environ.get('SECRET_KEY')
    if env:
        return env
    path = os.path.join(tempfile.gettempdir(), 'otp_page_secret_key')
    try:
        with open(path, 'r') as fh:
            val = fh.read().strip()
            if val:
                return val
    except OSError:
        pass
    val = secrets.token_hex(32)
    try:
        with open(path, 'w') as fh:
            fh.write(val)
        os.chmod(path, 0o600)
    except OSError:
        pass
    return val


app = Flask(__name__)
app.secret_key = _load_secret()
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE='Lax')


# ─── tiny helpers ───
def e(s) -> str:
    return _html.escape('' if s is None else str(s), quote=True)


_ICONS = {
    'mail':   '<rect width="20" height="16" x="2" y="4" rx="2"/><path d="m22 7-10 6L2 7"/>',
    'send':   '<path d="m22 2-7 20-4-9-9-4z"/><path d="M22 2 11 13"/>',
    'shield': '<path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/>',
    'copy':   '<rect width="14" height="14" x="8" y="8" rx="2"/><path d="M4 16c-1.1 0-2-.9-2-2V4c0-1.1.9-2 2-2h10c1.1 0 2 .9 2 2"/>',
    'key':    '<circle cx="7.5" cy="15.5" r="5.5"/><path d="m21 2-9.6 9.6"/><path d="m15.5 7.5 3 3L22 7l-3-3"/>',
    'inbox':  '<polyline points="22 12 16 12 14 15 10 15 8 12 2 12"/><path d="M5.45 5.11 2 12v6a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-6l-3.45-6.89A2 2 0 0 0 16.76 4H7.24a2 2 0 0 0-1.79 1.11z"/>',
    'clock':  '<circle cx="12" cy="12" r="10"/><polyline points="12 6 12 12 16 14"/>',
    'refresh': '<path d="M21 12a9 9 0 0 0-9-9 9.75 9.75 0 0 0-6.74 2.74L3 8"/><path d="M3 3v5h5"/><path d="M3 12a9 9 0 0 0 9 9 9.75 9.75 0 0 0 6.74-2.74L21 16"/><path d="M16 16h5v5"/>',
}


def scrub(s) -> str:
    """Hide the upstream provider name from anything shown to the user."""
    return re.sub(r'mail\s*gen(\.shop)?', 'server', str(s), flags=re.I)


def icon(n: str) -> str:
    return '<svg class="i" viewBox="0 0 24 24" aria-hidden="true">' + _ICONS.get(n, '') + '</svg>'


def date_line(d, cls: str) -> str:
    """Small 'clock + BD date/time' line. d must already be BD-formatted text."""
    return ('<div class="%s">%s<span>%s</span></div>' % (cls, icon('clock'), e(d))) if d else ''


def otp_svg(p: str) -> str:
    return '<svg class="i" viewBox="0 0 24 24" aria-hidden="true">' + p + '</svg>'


_EMAIL_RE = re.compile(r"^[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)+$")


def valid_email(s: str) -> bool:
    return bool(_EMAIL_RE.match(s))


# ─── TOTP (local, no API) ───
_B32 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ234567'


def base32_decode_raw(s: str):
    s = re.sub(r'[\s=\-]+', '', s).upper()
    if not re.fullmatch(r'[A-Z2-7]+', s):
        return None
    bits = ''.join(format(_B32.index(c), '05b') for c in s)
    out = bytearray()
    for i in range(0, len(bits) - len(bits) % 8, 8):
        out.append(int(bits[i:i + 8], 2))
    return bytes(out) if out else None


def totp_code(secret: str):
    # accept otpauth:// URL
    m = re.search(r'secret=([^&\s]+)', secret, re.I)
    if m:
        secret = unquote_plus(m.group(1))
    key = base32_decode_raw(secret)
    if key is None:
        return None
    h = hmac.new(key, struct.pack('>Q', int(time.time()) // 30), hashlib.sha1).digest()
    o = h[19] & 15
    n = ((h[o] & 0x7f) << 24) | (h[o + 1] << 16) | (h[o + 2] << 8) | h[o + 3]
    return str(n % 1000000).zfill(6)


def totp_remaining() -> int:
    return 30 - (int(time.time()) % 30)


# ─── rate limiter (tmp-file, no DB needed) ───
def rate_ok() -> bool:
    fwd = request.headers.get('X-Forwarded-For') or request.remote_addr or 'x'
    ip = fwd.split(',')[0].strip()
    f = os.path.join(tempfile.gettempdir(), 'otp_rl_' + hashlib.md5(ip.encode()).hexdigest())
    now = int(time.time())
    a = []
    try:
        with open(f, 'r') as fh:
            for x in fh.read().split(','):
                x = x.strip()
                if x.isdigit() and int(x) > now - 60:
                    a.append(int(x))
    except OSError:
        pass
    if len(a) >= RATE_PER_MIN:
        return False
    a.append(now)
    try:
        with open(f, 'w') as fh:
            fh.write(','.join(map(str, a)))
    except OSError:
        pass
    return True


# ─── dongvanfb API call (email|refresh_token|client_id) ───
def dv_call(email: str, refresh_token: str, client_id: str) -> dict:
    """Hotmail/Outlook inbox dongvanfb থেকে পড়ে। রিটার্ন otp_parse_response এর উপযোগী shape এ:
    সফল হলে {'messages': [...]}, ব্যর্থ হলে {'error': '...'}।"""
    body = {'email': email, 'refresh_token': refresh_token, 'client_id': client_id}
    errors = []

    try:
        res = requests.post(DONGVAN_MESSAGES_URL, data=json.dumps(dict(body, list_mail='all')),
                            headers={'Content-Type': 'application/json'}, timeout=(10, 45)).json()
        if res.get('status'):
            msgs = []
            for m in res.get('messages') or []:
                if not isinstance(m, dict):
                    continue
                frm = m.get('from')
                if isinstance(frm, list):
                    frm = ', '.join('%s <%s>' % (x.get('name') or '', x.get('address') or '')
                                    for x in frm if isinstance(x, dict))
                msgs.append({
                    'subject': m.get('subject'), 'from': frm, 'date': m.get('date'),
                    'code': m.get('code'), 'message': m.get('message'),
                })
            return {'messages': msgs}
        errors.append(str(res.get('content') or res.get('message') or 'messages API ব্যর্থ')[:150])
    except requests.RequestException:
        return {'error': 'Connection failed. Please try again.'}
    except Exception as ex:
        errors.append(str(ex)[:150])

    try:
        res = requests.post(DONGVAN_CODE_URL, data=json.dumps(dict(body, type='all')),
                            headers={'Content-Type': 'application/json'}, timeout=(10, 45)).json()
        if res.get('status'):
            if not res.get('code'):
                return {'messages': []}
            date = str(res.get('date') or '').strip(' "')
            try:   # API এর সময় ভিয়েতনামের (UTC+7) ধরা হয়েছে
                d = datetime.strptime(date, '%H:%M - %d/%m/%Y').replace(tzinfo=timezone(timedelta(hours=7)))
                date = d.isoformat()
            except ValueError:
                pass
            content = str(res.get('content') or '')
            return {'messages': [{'subject': content, 'from': '', 'date': date,
                                  'code': res['code'], 'message': content}]}
        errors.append(str(res.get('content') or res.get('message') or 'graph_code API ব্যর্থ')[:150])
    except requests.RequestException:
        return {'error': 'Connection failed. Please try again.'}
    except Exception as ex:
        errors.append(str(ex)[:150])

    return {'error': ' / '.join(errors)}


# ─── MailGen API call (Edu mail / Roundcube / 2FA এর জন্য, আগের মতোই) ───
def mg_call(endpoint: str, payload: dict) -> dict:
    url = MAILGEN_BASE.rstrip('/') + '/' + endpoint.lstrip('/')
    try:
        resp = requests.post(
            url,
            data=json.dumps(payload),
            headers={'Content-Type': 'application/json', 'Accept': 'application/json'},
            timeout=(10, 45),
        )
    except requests.RequestException as ex:
        return {'_http': 0, 'error': 'Connection failed. Please try again.'}

    code = resp.status_code
    raw = resp.text
    if raw == '':
        return {'_http': 0, 'error': 'Connection failed. Please try again.'}

    try:
        j = json.loads(raw)
    except ValueError:
        j = None
    if isinstance(j, list):
        j = {}
    if not isinstance(j, dict):
        return {'_http': code, 'error': 'Bad response (HTTP %d)' % code}

    j['_http'] = code
    return j


# ─── extract code from a single message dict ───
def otp_pick_code(m: dict):
    # prefer the API's own code field (it's already extracted for us)
    c = m.get('code')
    if c and isinstance(c, str) and re.fullmatch(r'\d{4,8}', c.strip(), re.A):
        return c.strip()

    # fallback: parse subject + preview/message text
    body = ''
    for k in ('message', 'text', 'body', 'preview', 'snippet'):
        v = m.get(k)
        if v and isinstance(v, str):
            body = v
            break
    texts = [str(m.get('subject') or ''), body]
    for t in texts:
        if t.strip() == '':
            continue
        x = re.search(r'\b(?:code|otp|pin|passcode|token)\b[^0-9\n]{0,30}?\b(\d{4,8})\b', t, re.I | re.A)
        if x:
            return x.group(1)
        x = re.search(r'\b(\d{4,8})\b(?=\s+(?:is|as)\s+your)', t, re.I | re.A)
        if x:
            return x.group(1)
        x = re.search(r'\b(\d{3})[-\s](\d{3})\b', t, re.A)
        if x:
            return x.group(1) + x.group(2)
        x = re.search(r'\b(\d{6})\b', t, re.A)
        if x:
            return x.group(1)
        for n in re.findall(r'\b(\d{4,8})\b', t, re.A):
            if not (len(n) == 4 and 1900 <= int(n) <= 2100):
                return n
    return None


# ─── get body text for "Full mail" viewer ───
_HTML_TAG_RE = re.compile(r'</?(html|body|div|p|table|br|span|a|img|td|h[1-6])\b', re.I)


def otp_mail_body(m: dict):
    for k in ('html', 'htmlBody', 'message', 'text', 'body', 'preview', 'snippet'):
        v = m.get(k)
        if not isinstance(v, str) or v.strip() == '':
            continue
        v = v[:400000]
        return v, bool(_HTML_TAG_RE.search(v))
    return '', False


# ─── run one OTP request ───
def otp_run(tab: str, raw: str) -> dict:
    r = {'err': '', 'apiErr': '', 'messages': [], 'found': None, 'totp': None, 'empty': False}

    # grab first non-empty line
    first = ''
    for l in re.split(r'\r\n|\r|\n', raw):
        l = l.strip()
        if l != '':
            first = l
            break
    if first == '':
        r['err'] = 'Please enter your details first.'
        return r
    if len(first.encode('utf-8')) > 2000:
        r['err'] = 'Input is too long.'
        return r

    # ── TOTP (no API call) ──
    if tab == 'totp':
        code = totp_code(first)
        if code is None:
            r['err'] = 'Invalid 2FA key. Use a Base32 key such as JBSWY3DPEHPK3PXP.'
        else:
            r['totp'] = {'code': code, 'rem': totp_remaining()}
        return r

    # ── Edu mail ──
    if tab == 'email':
        email = first.lower()
        if not valid_email(email):
            r['err'] = 'Invalid email address.'
            return r
        # POST /api/edu-mail   { "email": "..." }
        res = mg_call('/api/edu-mail', {'email': email})
        return otp_parse_response(r, res)

    # ── Hotmail / Outlook (dongvanfb) ──
    if tab == 'hotmail':
        parts = [p.strip() for p in first.split('|')]
        if len(parts) < 3 or not valid_email(parts[0]) or not parts[1] or not parts[2]:
            r['err'] = 'Invalid format. Use: email|refresh_token|client_id'
            return r
        res = dv_call(parts[0], parts[1], parts[2])
        return otp_parse_response(r, res)

    # ── Roundcube ──
    if tab == 'roundcube':
        parts = [p.strip() for p in first.split('|')]
        if len(parts) < 2 or not valid_email(parts[0]):
            r['err'] = 'Invalid format. Use: user@wmhotmail.com|password'
            return r
        # POST /api/get-inbox   { "data": "...", "mode": "roundcube" }
        res = mg_call('/api/get-inbox', {'data': first, 'mode': 'roundcube'})
        return otp_parse_response(r, res)

    r['err'] = 'Unknown tab.'
    return r


def otp_parse_response(r: dict, res: dict) -> dict:
    # rate limit
    if res.get('_http', 0) == 429:
        wait = res.get('retry_after') or '?'
        r['apiErr'] = 'Rate limit exceeded. Try again in %s seconds.' % wait
        return r
    # messages array
    msgs = res.get('messages')
    if msgs and isinstance(msgs, list):
        r['messages'] = msgs
        for m in msgs:
            if not isinstance(m, dict):
                continue
            c = otp_pick_code(m)
            if c:
                r['found'] = {'code': c}
                break
        return r
    # explicit error
    if res.get('error'):
        err = res['error']
        r['apiErr'] = err if isinstance(err, str) else json.dumps(err, ensure_ascii=False)
        return r
    st = res.get('status')
    if st and isinstance(st, str) and st.lower() != 'success':
        r['apiErr'] = st
        return r
    r['empty'] = True
    return r


# ─── bulk Hotmail/Outlook read (one request fetches up to 1000 accounts) ───
_LINE_SPLIT_RE = re.compile(r'\r\n|\r|\n')


_UUID_RE = re.compile(r'^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$')


def parse_hotmail_line(line: str):
    """email|refresh_token|client_id — পাসওয়ার্ড/রিকভারি মেইলের মতো বাড়তি অংশ থাকলেও,
    আর refresh_token ও client_id যেকোনো ক্রমে থাকলেও, ঠিক তিনটা চিনে নেয়।"""
    parts = [p.strip() for p in line.split('|') if p.strip()]
    email = next((p for p in parts if valid_email(p)), None)
    if email is None:
        return None
    rest = [p for p in parts if p != email]
    client_id = next((p for p in rest if _UUID_RE.match(p)), None)
    rest2 = [p for p in rest if p != client_id]
    token = next((p for p in rest2 if p.startswith('M.')), None) or \
            (max(rest2, key=len) if rest2 else None)
    if not client_id or not token:
        return None
    return email, token, client_id


def fetch_hotmail_account(line: str) -> dict:
    """Fetch the latest inbox code for ONE 'email|refresh_token|client_id|client_secret' line."""
    parsed = parse_hotmail_line(line)
    if parsed is None:
        shown = (line.split('|', 1)[0].strip() or line.strip())[:60]
        return {'email': shown, 'ok': False, 'code': None, 'subject': '', 'date': '',
                'err': 'Invalid format. Use: email|refresh_token|client_id'}

    email = parsed[0].lower()
    res = dv_call(parsed[0], parsed[1], parsed[2])
    base = {'err': '', 'apiErr': '', 'messages': [], 'found': None, 'totp': None, 'empty': False}
    r = otp_parse_response(base, res)

    if r['apiErr']:
        return {'email': email, 'ok': False, 'code': None, 'subject': '', 'date': '', 'err': r['apiErr']}

    if r['messages']:
        m = r['messages'][0] if isinstance(r['messages'][0], dict) else {}
        return {
            'email': email, 'ok': True,
            'code': otp_pick_code(m) if m else None,
            'subject': str(m.get('subject') or '(no subject)'),
            'date': bd_time(m.get('date')),
            'err': '',
        }
    return {'email': email, 'ok': True, 'code': None, 'subject': '', 'date': '', 'err': ''}


def otp_run_bulk(raw: str) -> list:
    """Process every non-empty line as its own account, in parallel, up to BULK_MAX_LINES."""
    lines = []
    for l in _LINE_SPLIT_RE.split(raw):
        l = l.strip()
        if l:
            lines.append(l)
        if len(lines) >= BULK_MAX_LINES:
            break
    if not lines:
        return []

    results = [None] * len(lines)
    with ThreadPoolExecutor(max_workers=BULK_WORKERS) as ex:
        futs = {ex.submit(fetch_hotmail_account, l): i for i, l in enumerate(lines)}
        for fut in as_completed(futs):
            i = futs[fut]
            try:
                results[i] = fut.result()
            except Exception:
                shown = (lines[i].split('|', 1)[0].strip() or lines[i])[:60]
                results[i] = {'email': shown, 'ok': False, 'code': None, 'subject': '',
                               'date': '', 'err': 'Request failed.'}

    for i, r in enumerate(results):
        r['idx'] = i
        r['line'] = lines[i]
    return results


def otp_bulk_html(accounts: list) -> str:
    if not accounts:
        return ('<div class="otp-box otp-none"><div class="em">📭</div><b>No accounts</b>'
                '<p>Paste at least one account line.</p></div>')

    found = sum(1 for a in accounts if a.get('ok') and a.get('code'))
    o = ['<div class="otp-found">%d account(s) &bull; %d code(s) found</div>' % (len(accounts), found)]
    o.append('<div class="bk-list">')
    for a in accounts:
        idx = a['idx']
        o.append('<div class="bk-row" data-idx="%d">' % idx)
        o.append(
            '<div class="bk-top"><div class="bk-mail">%s</div>'
            '<div class="bk-btns">'
            '<button type="button" class="bk-all" data-idx="%d" aria-label="See all messages">%s<span>See all</span></button>'
            '<button type="button" class="bk-ref" data-idx="%d" aria-label="Refresh">%s<span>Refresh</span></button>'
            '</div></div>'
            % (e(a.get('email') or '(unknown)'), idx, icon('inbox'), idx, icon('refresh'))
        )
        o.append('<div class="bk-body">')
        o.append(_bk_body_html(a))
        o.append('</div></div>')
    o.append('</div>')
    return ''.join(o)


def _messages_cards_html(messages: list) -> str:
    """Render the full inbox (all messages) of ONE bulk-row account, with a Full mail button each."""
    if not messages:
        return ('<div class="otp-box otp-none" style="margin-top:8px"><div class="em">📭</div>'
                '<b>No messages found</b></div>')
    o = []
    for i, m in enumerate(messages[:15]):
        if not isinstance(m, dict):
            continue
        code = otp_pick_code(m)
        o.append('<div class="mc">')
        if code:
            o.append(
                '<div class="mc-top"><div class="mc-code">%s</div>'
                '<button type="button" class="mc-cp" data-code="%s" aria-label="Copy" title="Copy code">%s</button></div>'
                % (e(code), e(code), icon('copy'))
            )
        subj = m.get('subject') or '(no subject)'
        frm = m.get('from')
        frm = 'Unknown' if frm is None or frm == '' else str(frm)
        o.append('<div class=\"mc-sub\">%s</div>' % e(subj))
        o.append('<div class=\"mc-meta\">%s</div>' % e(frm))
        o.append(date_line(bd_time(m.get('date')), 'mc-date'))
        o.append('<button type="button" class="mc-full" data-i="%d">Full mail</button>' % i)
        o.append('</div>')
    return ''.join(o)


def _bk_body_html(a: dict) -> str:
    if a.get('err'):
        return '<div class="bk-code bk-err">%s</div>' % e(a['err'])
    if a.get('code'):
        sub = ('<div class="bk-sub">%s</div>' % e(a['subject'])) if a.get('subject') else ''
        return ('<div class="bk-top2"><div class="bk-code">%s</div>'
                '<button type="button" class="bk-cp" data-code="%s" aria-label="Copy">%s</button></div>%s%s'
                % (e(a['code']), e(a['code']), icon('copy'), sub, date_line(a.get('date'), 'bk-date')))
    return '<div class="bk-code bk-dim">No code yet</div>' + date_line(a.get('date'), 'bk-date')


# ─── HTML for result area (used by AJAX) ───
def otp_out_html(r: dict) -> str:
    o = []
    if r['err']:
        o.append('<div class="otp-err">' + e(r['err']) + '</div>')
    if r['apiErr']:
        o.append('<div class="otp-err"><b>Error:</b> ' + e(scrub(r['apiErr'])) + '</div>')

    if r['totp']:
        c = r['totp']['code']
        pretty = c[:3] + ' ' + c[3:]
        rem = int(r['totp']['rem'])
        o.append(
            '<div class="otp-result" data-totp data-rem="%d">'
            '<div class="lb">%s 2FA code</div>'
            '<div class="code">%s</div>'
            '<div class="tm"><span class="bar"><i></i></span><b class="sec">%ds</b></div>'
            '<button type="button" class="cp" data-code="%s">%s<span>Copy code</span></button>'
            '</div>' % (rem, icon('shield'), e(pretty), rem, e(c), icon('copy'))
        )

    if r['messages']:
        lst = r['messages'][:15]
        o.append('<div class="otp-found">%d email(s) found</div>' % len(lst))
        for i, m in enumerate(lst):
            if not isinstance(m, dict):
                continue
            code = otp_pick_code(m)
            o.append('<div class="mc">')
            if code:
                o.append(
                    '<div class="mc-top">'
                    '<div class="mc-code">%s</div>'
                    '<button type="button" class="mc-cp" data-code="%s" aria-label="Copy" title="Copy code">%s</button>'
                    '</div>' % (e(code), e(code), icon('copy'))
                )
            subj = m.get('subject') or '(no subject)'
            frm = m.get('from')
            frm = 'Unknown' if frm is None or frm == '' else str(frm)
            o.append('<div class=\"mc-sub\">%s</div>' % e(subj))
            o.append('<div class=\"mc-meta\">%s</div>' % e(frm))
            o.append(date_line(bd_time(m.get('date')), 'mc-date'))
            o.append('<button type="button" class="mc-full" data-i="%d">Full mail</button>' % i)
            o.append('</div>')
    elif r['empty']:
        o.append(
            '<div class="otp-box otp-none"><div class="em">📭</div><b>No messages found</b>'
            '<p>The inbox is empty or no verification code was received.</p></div>'
        )
    return ''.join(o)


# ═══ Page config ═══
TABS = ['hotmail', 'email', 'roundcube', 'totp']

PANES = {
    'hotmail': {
        'icon': 'mail', 'title': 'Hotmail & Outlook', 'tab': 'Hotmail',
        'btn': 'Read All', 'busy': 'Reading inbox…', 'mailbox': True, 'multi': True,
        'hint': 'Paste one account per line (up to 1000) to read the latest code from each inbox.',
        'ph': 'user@outlook.com|refresh_token|client_id\nuser2@hotmail.com|refresh_token|client_id',
        'fmt': '<code>email | refresh_token | client_id</code> &mdash; one per line',
        'tips': [
            'Supported: <code>@hotmail.com</code> <code>@outlook.com</code> <code>@live.com</code>',
            'One account per line, up to 1000 lines at once.',
            'Each account gets its own Refresh button to pull the latest code without reloading.',
            'Your credentials are never stored.',
        ],
    },
    'email': {
        'icon': 'inbox', 'title': 'Edu / Fake Mail', 'tab': 'Edu Mail',
        'btn': 'Get Code', 'busy': 'Checking inbox…', 'mailbox': False, 'multi': False,
        'hint': 'Enter a Gmail Edu or EmailFake address — no password required.',
        'ph': 'user@emailfake.com',
        'fmt': '<code>email</code> (emailfake / Gmail Edu)',
        'tips': [
            'Just enter the address — no password needed.',
            'Example: <code>user@emailfake.com</code>',
            'Only works with Gmail Edu / EmailFake accounts.',
        ],
    },
    'roundcube': {
        'icon': 'send', 'title': 'Roundcube (wmhotmail)', 'tab': 'Roundcube',
        'btn': 'Get Code', 'busy': 'Checking inbox…', 'mailbox': False, 'multi': False,
        'hint': 'Enter wmhotmail.com credentials to read via Roundcube webmail.',
        'ph': 'user@wmhotmail.com|password',
        'fmt': '<code>email | password</code> (wmhotmail.com accounts)',
        'tips': [
            'Only works with <code>@wmhotmail.com</code> accounts.',
            'Uses Roundcube webmail mode.',
            'Your credentials are never stored.',
        ],
    },
    'totp': {
        'icon': 'shield', 'title': '2FA Key', 'tab': '2FA Key',
        'btn': 'Get 2FA Code', 'busy': 'Generating…', 'mailbox': False, 'multi': False,
        'hint': 'Paste your Base32 secret key to generate the current 6-digit code.',
        'ph': 'JBSWY3DPEHPK3PXP',
        'fmt': '<code>BASE32_SECRET</code> or full <code>otpauth://</code> URL',
        'tips': [
            'The code refreshes every 30 seconds automatically.',
            'Calculated locally — your key is never sent to any server.',
            'Spaces and dashes in the key are stripped automatically.',
        ],
    },
}

PASTE_SVG = '<rect width="8" height="4" x="8" y="2" rx="1"/><path d="M16 4h2a2 2 0 0 1 2 2v14a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V6a2 2 0 0 1 2-2h2"/>'
CLEAR_SVG = '<circle cx="12" cy="12" r="10"/><path d="m15 9-6 6"/><path d="m9 9 6 6"/>'

PAGE_HEAD = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="robots" content="noindex,nofollow">
<title>Read OTP</title>
<style>
*{box-sizing:border-box}
html{-webkit-text-size-adjust:100%;font-size:16px}
body{margin:0;min-height:100vh;background:#f1f4f9;color:#1e293b;font:.94rem/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;padding:16px 12px 40px;padding-left:max(12px,env(safe-area-inset-left));padding-right:max(12px,env(safe-area-inset-right));padding-bottom:max(40px,env(safe-area-inset-bottom))}
h2,h3,h4,p,ul{margin:0}
code{background:#fff;padding:1px 6px;border-radius:5px;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:0.87rem;color:#4338ca;border:1px solid #e0e7ff;overflow-wrap:anywhere;display:inline}
svg.i{width:1em;height:1em;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round;display:inline-block;vertical-align:-.1em}

/* ── layout ── */
.otp-wrap{width:100%;max-width:480px;margin:0 auto}

/* hero */
.otp-hero{display:flex;align-items:center;gap:12px;padding:14px 16px;margin-bottom:12px;border-radius:16px;color:#fff;position:relative;overflow:hidden;background:linear-gradient(135deg,#4338ca,#6d28d9);box-shadow:0 12px 26px -16px rgba(67,56,202,.7)}
.otp-hero::after{content:"";position:absolute;right:-34px;top:-52px;width:130px;height:130px;border-radius:50%;background:rgba(255,255,255,.09)}
.otp-hero .hb{position:relative;z-index:1;width:36px;height:36px;border-radius:11px;background:rgba(255,255,255,.18);border:1px solid rgba(255,255,255,.28);display:flex;align-items:center;justify-content:center;flex:none}
.otp-hero .hb svg.i{width:18px;height:18px}
.otp-hero div:last-child{position:relative;z-index:1;min-width:0}
.otp-hero h2{font-size:1.15rem;line-height:1.25;color:#fff}
.otp-hero p{margin-top:1px;font-size:0.9rem;line-height:1.4;color:rgba(255,255,255,.82)}

/* tabs — 4 columns */
.otp-tabs{display:grid;grid-template-columns:repeat(4,1fr);gap:4px;padding:4px;margin-bottom:12px;background:#eef1f6;border:1px solid #e2e8f0;border-radius:13px}
.otp-tabs button{display:flex;align-items:center;justify-content:center;gap:5px;min-width:0;padding:8px 4px;border:0;border-radius:10px;background:transparent;color:#64748b;font:inherit;font-size:0.84rem;font-weight:600;line-height:1.2;cursor:pointer;transition:background .15s,color .15s,box-shadow .15s;-webkit-tap-highlight-color:transparent}
.otp-tabs button svg.i{width:13px;height:13px;flex:none}
.otp-tabs button span{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.otp-tabs button:hover:not(.on){color:#334155;background:rgba(255,255,255,.6)}
.otp-tabs button.on{background:#fff;color:#4338ca;box-shadow:0 1px 3px rgba(15,23,42,.12),0 0 0 1px rgba(79,70,229,.1)}
@media(max-width:420px){.otp-tabs button svg.i{display:none}.otp-tabs button{font-size:0.8rem;padding:8px 2px}}

/* ── responsive scaling: phone → tablet → desktop ── */
@media(max-width:360px){html{font-size:14.5px}body{padding:12px 8px 32px}.otp-card{padding:13px}}
@media(min-width:600px){html{font-size:17px}.otp-wrap{max-width:620px}body{padding:28px 16px 56px}.otp-card{padding:22px}.otp-hero{padding:18px 22px}.otp-tabs button svg.i{display:inline-block}.otp-tabs button{padding:10px 6px}}
@media(min-width:1024px){html{font-size:18px}.otp-wrap{max-width:780px}body{padding:40px 24px 72px}.fm-sh{max-width:760px}}
@media(min-width:1024px) and (min-height:0){.otp-input{padding:12px 14px}.otp-go{padding:14px 18px}}

/* card */
.otp-card{background:#fff;border:1px solid #e2e8f0;border-radius:16px;padding:16px;box-shadow:0 1px 2px rgba(15,23,42,.04),0 10px 24px -16px rgba(30,27,75,.25);margin-bottom:12px}
.otp-pane[hidden]{display:none}
.otp-card h3{margin:0 0 3px;font-size:1.09rem;display:flex;align-items:center;gap:8px}
.ic{width:24px;height:24px;border-radius:8px;flex:none;background:#eef2ff;border:1px solid #e0e7ff;display:inline-flex;align-items:center;justify-content:center}
.ic svg.i{width:13px;height:13px;color:#4f46e5}
.otp-card .hint{font-size:0.92rem;color:#64748b;margin:0 0 11px;line-height:1.45}

/* input */
.otp-input{display:block;width:100%;padding:10px 12px;border:1.5px solid #d5dbe5;border-radius:11px;background:#f8fafc;color:#1e293b;font:inherit;font-size:0.97rem;line-height:1.45;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;transition:border .15s,box-shadow .15s,background .15s}
textarea.otp-input{min-height:72px;resize:vertical}
.otp-input:focus{outline:0;border-color:#4f46e5;background:#fff;box-shadow:0 0 0 3px rgba(79,70,229,.12)}
.otp-input::placeholder{color:#a0aabb}

/* format hint */
.otp-format{display:flex;align-items:flex-start;gap:8px;margin-top:8px;padding:8px 11px;background:#f6f8fb;border:1px solid #e6ebf2;border-radius:10px;font-size:0.87rem;color:#556275;line-height:1.5}
.otp-format svg.i{width:14px;height:14px;color:#4f46e5;flex:none;margin-top:1px}
.otp-format[hidden]{display:none}

/* email chip */
.otp-mail{display:flex;align-items:center;gap:8px;margin-top:8px;padding:6px 6px 6px 11px;background:#f0fdf4;border:1px solid #bbf0cc;border-radius:10px;font-size:0.9rem}
.otp-mail[hidden]{display:none}
.otp-mail .lbl{flex:none;font-size:0.76rem;font-weight:700;letter-spacing:.08em;text-transform:uppercase;color:#15803d}
.otp-mail .mv{flex:1;min-width:0;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-weight:600;color:#14532d;overflow-wrap:anywhere}
.mcp{flex:none;width:32px;height:32px;border:1px solid #bbf0cc;border-radius:9px;background:#fff;color:#15803d;display:flex;align-items:center;justify-content:center;cursor:pointer;transition:background .15s,transform .1s}
.mcp svg.i{width:16px;height:16px}
.mcp:active{transform:scale(.93)}
.mcp.done{background:#16a34a;border-color:#16a34a;color:#fff}

/* toolbar */
.otp-tools{display:flex;align-items:center;justify-content:space-between;gap:8px;margin:0 0 6px}
.otp-tools .tl{font-size:0.85rem;font-weight:600;color:#556275}
.otp-tools .tb{display:flex;gap:6px}
.tbtn{display:inline-flex;align-items:center;gap:5px;padding:5px 10px;border:1px solid #dfe5f7;background:#f5f6ff;color:#4338ca;border-radius:8px;font:inherit;font-size:0.85rem;font-weight:600;cursor:pointer;transition:background .15s,transform .1s}
.tbtn svg.i{width:13px;height:13px}
.tbtn:hover{background:#eceffd}
.tbtn:active{transform:scale(.96)}
.tbtn[data-act=clean]{color:#b45309;background:#fff7ed;border-color:#fde3c4}
.tbtn[data-act=clean]:hover{background:#ffedd5}

/* submit button */
.otp-go{display:flex;align-items:center;justify-content:center;gap:8px;width:100%;margin-top:11px;padding:12px 14px;border:0;border-radius:11px;color:#fff;font:inherit;font-weight:700;font-size:1.03rem;background:linear-gradient(135deg,#4f46e5,#6d28d9);box-shadow:0 8px 18px -10px rgba(79,70,229,.8),inset 0 1px 0 rgba(255,255,255,.2);cursor:pointer;transition:transform .12s,filter .15s}
.otp-go:hover{filter:brightness(1.06)}
.otp-go:active{transform:scale(.985)}
.otp-go svg.i{width:17px;height:17px}
.otp-go:disabled{opacity:.8;cursor:wait}
.otp-go.load svg.i{display:none}
.otp-go.load::before{content:"";width:15px;height:15px;border-radius:50%;border:2px solid rgba(255,255,255,.4);border-top-color:#fff;animation:otpSp .7s linear infinite}
@keyframes otpSp{to{transform:rotate(360deg)}}
@keyframes otpUp{from{opacity:0;transform:translateY(6px)}to{opacity:1;transform:none}}

/* info box */
.otp-info{margin-top:12px;padding:10px 12px;border-radius:11px;background:#f5f6ff;border:1px dashed #cfd6f7;font-size:0.9rem;color:#4338ca}
.otp-info h4{margin:0 0 5px;font-size:0.76rem;letter-spacing:.1em;text-transform:uppercase;display:flex;align-items:center;gap:6px}
.otp-info h4 svg.i{width:12px;height:12px}
.otp-info ul{padding:0;list-style:none}
.otp-info li{position:relative;padding:2px 0 2px 14px;color:#556275;line-height:1.5}
.otp-info li::before{content:"";position:absolute;left:3px;top:.72em;width:4px;height:4px;border-radius:50%;background:#6366f1}

/* ── results ── */
.otp-out>*{animation:otpUp .3s both}
.otp-err{background:#fef2f2;color:#b91c1c;padding:10px 12px;border-radius:11px;margin-bottom:12px;font-size:0.97rem;border:1px solid #fecaca}

/* TOTP result */
.otp-result{position:relative;overflow:hidden;text-align:center;padding:18px 16px 16px;margin-bottom:12px;border-radius:16px;background:linear-gradient(135deg,#ecfdf3,#f7fefa);border:1px solid #a7e8be}
.otp-result::before{content:"";position:absolute;left:0;right:0;top:0;height:3px;background:linear-gradient(90deg,#16a34a,#4ade80,#16a34a)}
.otp-result .lb{display:inline-flex;align-items:center;gap:6px;font-size:0.78rem;font-weight:700;letter-spacing:.1em;text-transform:uppercase;color:#15803d}
.otp-result .lb svg.i{width:13px;height:13px}
.otp-result .code{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:2.38rem;font-weight:800;letter-spacing:.18em;line-height:1.15;margin:6px 0 10px;color:#15803d;word-break:break-all}
.otp-result .tm{display:flex;align-items:center;gap:10px;max-width:240px;margin:0 auto 12px}
.otp-result .bar{flex:1;height:5px;border-radius:99px;background:#cdeed8;overflow:hidden}
.otp-result .bar i{display:block;height:100%;width:100%;border-radius:99px;background:#16a34a;transition:width .3s linear,background .3s}
.otp-result .bar.low i{background:#f59e0b}
.otp-result .sec{font-size:0.9rem;font-weight:700;color:#15803d;min-width:28px;text-align:right}
.otp-result .cp{display:inline-flex;align-items:center;gap:7px;padding:9px 20px;border:0;border-radius:10px;background:#16a34a;color:#fff;font:inherit;font-weight:600;font-size:0.97rem;box-shadow:0 8px 16px -8px rgba(22,163,74,.8);cursor:pointer;transition:transform .12s}
.otp-result .cp:active{transform:scale(.97)}
.otp-result .cp svg.i{width:15px;height:15px}
.otp-result .cp.done{background:#15803d}

/* mail list */
.otp-found{text-align:center;color:#16a34a;font-weight:600;font-size:0.94rem;margin:2px 0 10px}
.otp-none{text-align:center;padding:24px 16px;background:#fff;border:1px solid #e2e8f0;border-radius:16px;margin-bottom:12px}
.otp-none .em{font-size:1.94rem;margin-bottom:4px}
.otp-none b{font-size:1.03rem}
.otp-none p{color:#64748b;font-size:0.92rem;margin:5px 0 0}
.mc{background:#fff;border:1px solid #e2e8f0;border-radius:16px;padding:12px;margin-bottom:10px;box-shadow:0 1px 2px rgba(15,23,42,.04),0 10px 22px -16px rgba(30,27,75,.25)}
.mc-top{display:flex;gap:8px;margin-bottom:10px}
.mc-code{flex:1;min-width:0;display:flex;align-items:center;justify-content:center;padding:9px 8px;border:1.5px dashed #6366f1;border-radius:12px;background:#eef2ff;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:1.67rem;font-weight:800;letter-spacing:.2em;color:#4338ca;word-break:break-all;text-indent:.2em}
.mc-cp{flex:none;width:46px;border:1px solid #e2e8f0;border-radius:12px;background:#fff;color:#4f46e5;display:flex;align-items:center;justify-content:center;cursor:pointer;transition:background .15s,transform .1s}
.mc-cp svg.i{width:18px;height:18px}
.mc-cp:active{transform:scale(.95)}
.mc-cp.done{background:#16a34a;border-color:#16a34a;color:#fff}
.mc-sub{font-weight:700;font-size:1.01rem;line-height:1.35;color:#1e293b;overflow-wrap:anywhere}
.mc-meta{margin:3px 0 10px;color:#7b8798;font-size:0.85rem;overflow-wrap:anywhere}
.mc-full{display:block;width:100%;padding:9px;border:0;border-radius:10px;background:linear-gradient(135deg,#4f46e5,#6d28d9);color:#fff;font:inherit;font-weight:600;font-size:0.97rem;cursor:pointer;transition:filter .15s,transform .1s}
.mc-full:hover{filter:brightness(1.07)}
.mc-full:active{transform:scale(.985)}

/* bulk account list */
.bk-list{display:flex;flex-direction:column;gap:8px}
.bk-row{background:#fff;border:1px solid #e2e8f0;border-radius:13px;padding:10px 11px}
.bk-row.bk-expanded{background:#fbfbff;border-color:#dfe5f7}
.bk-top{display:flex;align-items:center;gap:8px;flex-wrap:wrap}
.bk-mail{flex:1 1 150px;min-width:0;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:0.9rem;font-weight:600;color:#1e293b;overflow-wrap:anywhere}
.bk-btns{flex:none;display:flex;gap:6px;margin-left:auto}
.bk-ref,.bk-all{flex:none;display:inline-flex;align-items:center;gap:7px;padding:10px 16px;min-height:42px;border:1px solid #dfe5f7;background:#f5f6ff;color:#4338ca;border-radius:11px;font:inherit;font-size:0.95rem;font-weight:700;cursor:pointer;transition:background .15s,transform .1s}
.bk-ref svg.i,.bk-all svg.i{width:16px;height:16px;transition:transform .5s}
.bk-ref:hover,.bk-all:hover{background:#eceffd}
.bk-ref:active,.bk-all:active{transform:scale(.95)}
.bk-ref:disabled,.bk-all:disabled{opacity:.6;cursor:wait}
.bk-ref.spin svg.i{animation:otpSp 1s linear infinite}
.bk-body{margin-top:7px}
.bk-all-list{margin-top:10px;padding-top:10px;border-top:1px dashed #e6ebf2;display:flex;flex-direction:column;gap:8px}
.bk-all-list .mc{box-shadow:none}
.bk-top2{display:flex;align-items:center;gap:8px}
.bk-code{flex:1;min-width:0;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:1.21rem;font-weight:800;letter-spacing:.12em;color:#4338ca;background:#eef2ff;border:1px dashed #6366f1;border-radius:9px;padding:6px 9px;word-break:break-all}
.bk-code.bk-dim{background:#f6f8fb;border-style:solid;border-color:#e6ebf2;color:#8b96a8;font-weight:600;font-size:0.92rem;letter-spacing:0}
.bk-code.bk-err{background:#fef2f2;border-style:solid;border-color:#fecaca;color:#b91c1c;font-weight:600;font-size:0.9rem;letter-spacing:0}
.bk-cp{flex:none;width:36px;height:36px;border:1px solid #e2e8f0;border-radius:9px;background:#fff;color:#4f46e5;display:flex;align-items:center;justify-content:center;cursor:pointer;transition:background .15s,transform .1s}
.bk-cp svg.i{width:15px;height:15px}
.bk-cp:active{transform:scale(.95)}
.bk-cp.done{background:#16a34a;border-color:#16a34a;color:#fff}
.mc-date,.bk-date{display:flex;align-items:center;gap:6px;color:#64748b;font-size:0.88rem;font-weight:600;margin:0 0 10px}
.bk-date{margin:6px 0 0}
.mc-date svg.i,.bk-date svg.i{width:14px;height:14px;color:#6366f1;flex:none}
.bk-sub{margin-top:5px;font-size:0.85rem;color:#7b8798;overflow-wrap:anywhere}

/* full mail dialog */
.fm{position:fixed;inset:0;z-index:3500;display:none;align-items:center;justify-content:center;padding:14px}
.fm.open{display:flex}
.fm-bd{position:absolute;inset:0;background:rgba(15,23,42,.55)}
.fm-sh{position:relative;display:flex;flex-direction:column;width:100%;max-width:560px;height:min(86vh,720px);background:#fff;border-radius:16px;overflow:hidden;box-shadow:0 24px 60px rgba(15,23,42,.35)}
.fm-h{display:flex;gap:10px;align-items:flex-start;padding:13px 14px;border-bottom:1px solid #eef1f6}
.fm-t{flex:1;min-width:0}
.fm-t b{display:block;font-size:1.06rem;line-height:1.35;color:#1e293b;overflow-wrap:anywhere}
.fm-t small{display:block;margin-top:2px;color:#7b8798;font-size:0.85rem;overflow-wrap:anywhere}
.fm-x{flex:none;width:30px;height:30px;border:0;border-radius:50%;background:#f1f5f9;color:#475569;font-size:20px;line-height:1;cursor:pointer}
.fm-b{flex:1;min-height:0;overflow:auto;background:#fff}
.fm-b iframe{display:block;width:100%;height:100%;border:0;background:#fff}
.fm-b pre{margin:0;padding:14px;white-space:pre-wrap;overflow-wrap:anywhere;font:inherit;font-size:0.97rem;line-height:1.6;color:#334155}
</style>
</head>
<body>
"""

PAGE_JS = r"""
(function(){
  var wrap = document.getElementById('otpWrap');
  if (!wrap) return;
  var csrf = wrap.dataset.csrf, timers = {}, busy = {}, mails = {}, bulkAccounts = {}, rowMails = {};

  function qs(s, r){ return (r||document).querySelector(s); }
  function qsa(s, r){ return [].slice.call((r||document).querySelectorAll(s)); }

  /* ── tabs ── */
  function setTab(t){
    qsa('.otp-tabs button').forEach(function(b){
      var on = b.dataset.tab === t;
      b.classList.toggle('on', on);
      b.setAttribute('aria-selected', on ? 'true' : 'false');
    });
    qsa('.otp-pane').forEach(function(p){ p.hidden = p.dataset.pane !== t; });
    try{ history.replaceState(null, '', '?tab=' + t); } catch(e){}
    if (t === 'totp' && qs('.otp-pane[data-pane="totp"] [data-totp]')) run('totp', true);
  }
  qsa('.otp-tabs button').forEach(function(b){
    b.addEventListener('click', function(){ setTab(b.dataset.tab); });
  });

  /* ── TOTP countdown ── */
  function startTotp(tab, out){
    clearInterval(timers[tab]);
    var el = qs('[data-totp]', out); if (!el) return;
    var end  = Date.now() + (parseInt(el.dataset.rem, 10) || 30) * 1000,
        bar  = qs('.bar', el),
        fill = qs('.bar i', el),
        sec  = qs('.sec', el),
        pane = out.parentNode;
    function tick(){
      if (pane.hidden || !document.body.contains(el)){ clearInterval(timers[tab]); return; }
      var left = Math.max(0, Math.ceil((end - Date.now()) / 1000));
      sec.textContent = left + 's';
      fill.style.width = (left / 30 * 100) + '%';
      bar.classList.toggle('low', left <= 5);
      if (left <= 0){ clearInterval(timers[tab]); run(tab, true); }
    }
    tick(); timers[tab] = setInterval(tick, 250);
  }

  /* ── email chip ── */
  var EM = /[A-Za-z0-9._%+\-]+@[A-Za-z0-9\-]+(?:\.[A-Za-z0-9\-]+)*\.[A-Za-z]{2,}/;
  function syncMail(f){
    var box = qs('.otp-mail', f); if (!box) return;
    var line = (f.elements.data.value.split(/\r?\n/)[0] || '').split('|')[0];
    var m = line.match(EM);
    box.hidden = !m;
    qs('.otp-format', f).hidden = !!m;
    if (m){ qs('.mv', box).textContent = m[0]; qs('.mcp', box).dataset.code = m[0]; }
  }

  /* ── clean pasted text ── */
  function clean(v){
    return String(v)
      .replace(/[\u200B-\u200D\uFEFF]/g, '')
      .replace(/\r/g, '')
      .split('\n')
      .map(function(l){ return l.split('|').map(function(x){ return x.trim(); }).join('|').trim(); })
      .filter(Boolean)
      .join('\n');
  }

  /* ── per-form listeners ── */
  qsa('.otp-form').forEach(function(f){
    var inp = f.elements.data;
    inp.addEventListener('input',  function(){ syncMail(f); });
    inp.addEventListener('paste',  function(){ setTimeout(function(){ inp.value = clean(inp.value); syncMail(f); }, 0); });

    f.addEventListener('click', function(e){
      var b = e.target.closest('.tbtn'); if (!b) return;
      var tab = f.dataset.tab, s = qs('span', b), orig = s.textContent;
      if (b.dataset.act === 'clean'){
        inp.value = ''; syncMail(f); clearInterval(timers[tab]); delete mails[tab];
        qs('.otp-out', f.closest('.otp-pane')).innerHTML = ''; inp.focus(); return;
      }
      // paste from clipboard
      function got(t){ inp.value = clean(t); syncMail(f); inp.focus(); s.textContent = 'Pasted!'; setTimeout(function(){ s.textContent = orig; }, 1300); }
      function hint(){ inp.focus(); s.textContent = 'Long-press to paste'; setTimeout(function(){ s.textContent = orig; }, 2200); }
      if (navigator.clipboard && navigator.clipboard.readText && window.isSecureContext)
        navigator.clipboard.readText().then(function(t){ t ? got(t) : hint(); }, hint);
      else hint();
    });
  });

  /* ── fetch OTP ── */
  function run(tab, silent){
    var pane = qs('.otp-pane[data-pane="' + tab + '"]'),
        f    = qs('form', pane),
        inp  = f.elements.data,
        btn  = qs('.otp-go', f),
        lab  = qs('span', btn),
        out  = qs('.otp-out', pane);

    if (!silent) inp.value = clean(inp.value);
    if (!inp.value.trim()){ inp.focus(); return; }
    if (busy[tab]) return;
    busy[tab] = true;
    if (!silent){
      btn.disabled = true;
      btn.classList.add('load');
      lab.textContent = btn.dataset.busy || 'Checking\u2026';
    }

    fetch(location.pathname, {
      method: 'POST',
      credentials: 'same-origin',
      headers: { 'X-Requested-With': 'fetch', 'Accept': 'application/json' },
      body: new URLSearchParams({ ajax: '1', csrf: csrf, tab: tab, data: inp.value })
    })
    .then(function(r){ return r.json().catch(function(){ throw new Error(r.status); }); })
    .then(function(j){
      out.innerHTML = j.html;
      mails[tab] = j.mails || [];
      startTotp(tab, out);
      if (!silent){
        var el = qs('.mc-top, .otp-result, .otp-err', out) || out;
        setTimeout(function(){ try{ el.scrollIntoView({ behavior: 'smooth', block: 'center' }); } catch(e){} }, 60);
      }
    })
    .catch(function(){
      if (!silent) out.innerHTML = '<div class="otp-err">Request failed. Check your connection or reload the page.</div>';
    })
    .then(function(){
      busy[tab] = false;
      btn.disabled = false;
      btn.classList.remove('load');
      lab.textContent = btn.dataset.label;
    });
  }

  /* ── bulk hotmail/outlook read: one row per pasted line ── */
  function runBulk(f){
    var tab  = f.dataset.tab,
        inp  = f.elements.data,
        btn  = qs('.otp-go', f),
        lab  = qs('span', btn),
        pane = f.closest('.otp-pane'),
        out  = qs('.otp-out', pane);

    inp.value = clean(inp.value);
    if (!inp.value.trim()){ inp.focus(); return; }
    if (busy[tab]) return;
    busy[tab] = true;
    btn.disabled = true;
    btn.classList.add('load');
    lab.textContent = btn.dataset.busy || 'Reading\u2026';

    fetch(location.pathname, {
      method: 'POST',
      credentials: 'same-origin',
      headers: { 'X-Requested-With': 'fetch', 'Accept': 'application/json' },
      body: new URLSearchParams({ ajax: '1', csrf: csrf, tab: tab, data: inp.value })
    })
    .then(function(r){ return r.json().catch(function(){ throw new Error(r.status); }); })
    .then(function(j){
      out.innerHTML = j.html;
      var map = {};
      (j.accounts || []).forEach(function(a){ map[a.idx] = a.line; });
      bulkAccounts[tab] = map;
      var el = qs('.bk-row, .otp-err', out) || out;
      setTimeout(function(){ try{ el.scrollIntoView({ behavior: 'smooth', block: 'center' }); } catch(e){} }, 60);
    })
    .catch(function(){
      out.innerHTML = '<div class="otp-err">Request failed. Check your connection or reload the page.</div>';
    })
    .then(function(){
      busy[tab] = false;
      btn.disabled = false;
      btn.classList.remove('load');
      lab.textContent = btn.dataset.label;
    });
  }

  /* refresh ONE account's latest code in place, no page reload */
  function refreshRow(tab, idx, btn){
    var line = (bulkAccounts[tab] || {})[idx];
    if (!line) return;
    var row = btn.closest('.bk-row'), body = qs('.bk-body', row);
    btn.disabled = true;
    btn.classList.add('spin');
    fetch(location.pathname, {
      method: 'POST',
      credentials: 'same-origin',
      headers: { 'X-Requested-With': 'fetch', 'Accept': 'application/json' },
      body: new URLSearchParams({ ajax: '1', csrf: csrf, tab: tab, refresh_line: '1', data: line })
    })
    .then(function(r){ return r.json().catch(function(){ throw new Error(r.status); }); })
    .then(function(j){ if (body && j.bodyHtml) body.innerHTML = j.bodyHtml; })
    .catch(function(){ /* keep previous value shown on failure */ })
    .then(function(){
      btn.disabled = false;
      btn.classList.remove('spin');
      if (row.classList.contains('bk-expanded')) loadAllInto(tab, idx, row);
    });
  }

  /* "See all": fetch every inbox message for ONE account and show it under the row */
  function loadAllInto(tab, idx, row){
    var line = (bulkAccounts[tab] || {})[idx];
    if (!line) return Promise.resolve();
    return fetch(location.pathname, {
      method: 'POST',
      credentials: 'same-origin',
      headers: { 'X-Requested-With': 'fetch', 'Accept': 'application/json' },
      body: new URLSearchParams({ ajax: '1', csrf: csrf, tab: tab, list_all: '1', idx: idx, data: line })
    })
    .then(function(r){ return r.json().catch(function(){ throw new Error(r.status); }); })
    .then(function(j){
      rowMails[idx] = j.mails || [];
      var listEl = qs('.bk-all-list', row);
      if (!listEl){ listEl = document.createElement('div'); listEl.className = 'bk-all-list'; row.appendChild(listEl); }
      listEl.innerHTML = j.html || '';
    })
    .catch(function(){
      var listEl = qs('.bk-all-list', row);
      if (!listEl){ listEl = document.createElement('div'); listEl.className = 'bk-all-list'; row.appendChild(listEl); }
      listEl.innerHTML = '<div class="otp-err">Request failed.</div>';
    });
  }

  function toggleAll(tab, idx, btn){
    var row = btn.closest('.bk-row'), lab = qs('span', btn);
    if (row.classList.contains('bk-expanded')){
      row.classList.remove('bk-expanded');
      var listEl = qs('.bk-all-list', row);
      if (listEl) listEl.innerHTML = '';
      lab.textContent = 'See all';
      return;
    }
    btn.disabled = true;
    loadAllInto(tab, idx, row).then(function(){
      row.classList.add('bk-expanded');
      lab.textContent = 'Hide all';
      btn.disabled = false;
    });
  }

  wrap.addEventListener('click', function(e){
    var b = e.target.closest('.bk-ref'); if (!b) return;
    var pane = b.closest('.otp-pane');
    refreshRow(pane.dataset.pane, parseInt(b.dataset.idx, 10), b);
  });

  wrap.addEventListener('click', function(e){
    var b = e.target.closest('.bk-all'); if (!b) return;
    var pane = b.closest('.otp-pane');
    toggleAll(pane.dataset.pane, parseInt(b.dataset.idx, 10), b);
  });

  qsa('.otp-form').forEach(function(f){
    f.addEventListener('submit', function(e){
      e.preventDefault();
      if (f.dataset.tab === 'hotmail') runBulk(f); else run(f.dataset.tab, false);
    });
    if (f.elements.data.tagName === 'TEXTAREA')
      f.elements.data.addEventListener('keydown', function(e){
        if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)){
          e.preventDefault();
          if (f.dataset.tab === 'hotmail') runBulk(f); else run(f.dataset.tab, false);
        }
      });
  });

  /* ── copy buttons ── */
  wrap.addEventListener('click', function(e){
    var b = e.target.closest('.cp, .mc-cp, .mcp, .bk-cp'); if (!b || !b.dataset.code) return;
    var t = b.dataset.code, s = qs('span', b), orig = s ? s.textContent : '';
    function done(){ if (s) s.textContent = 'Copied!'; b.classList.add('done'); setTimeout(function(){ if (s) s.textContent = orig; b.classList.remove('done'); }, 1600); }
    function fb(){ var a = document.createElement('textarea'); a.value = t; a.style.cssText = 'position:fixed;left:-9999px'; document.body.appendChild(a); a.select(); try{ document.execCommand('copy'); } catch(x){} document.body.removeChild(a); done(); }
    if (navigator.clipboard && window.isSecureContext) navigator.clipboard.writeText(t).then(done, fb); else fb();
  });

  /* ── full mail dialog ── */
  var FM = null;
  function buildFM(){
    FM = document.createElement('div');
    FM.className = 'fm';
    FM.setAttribute('aria-hidden', 'true');
    FM.innerHTML =
      '<div class="fm-bd" data-x></div>' +
      '<div class="fm-sh" role="dialog" aria-modal="true">' +
        '<div class="fm-h"><div class="fm-t"><b></b><small></small></div>' +
        '<button type="button" class="fm-x" data-x aria-label="Close">&times;</button></div>' +
        '<div class="fm-b"></div>' +
      '</div>';
    document.body.appendChild(FM);
    FM.addEventListener('click', function(e){ if (e.target.closest('[data-x]')) closeFM(); });
    document.addEventListener('keydown', function(e){ if (e.key === 'Escape' && FM.classList.contains('open')) closeFM(); });
  }
  function closeFM(){
    FM.classList.remove('open');
    FM.setAttribute('aria-hidden', 'true');
    qs('.fm-b', FM).innerHTML = '';
    document.documentElement.style.overflow = '';
  }
  function openFM(m){
    if (!FM) buildFM();
    qs('.fm-t b', FM).textContent = m.subject || '(no subject)';
    qs('.fm-t small', FM).textContent = [m.from, m.date].filter(Boolean).join(' \u2022 ');
    var box = qs('.fm-b', FM);
    box.innerHTML = '';
    if (!m.body){
      var pre = document.createElement('pre'); pre.textContent = 'Full message body is not available for this email.'; box.appendChild(pre);
    } else if (m.html){
      var fr = document.createElement('iframe');
      fr.setAttribute('sandbox', 'allow-popups allow-popups-to-escape-sandbox');
      fr.setAttribute('referrerpolicy', 'no-referrer');
      fr.srcdoc = '<base target="_blank"><meta name="viewport" content="width=device-width,initial-scale=1"><style>body{margin:12px;font-family:system-ui,sans-serif;font-size:16px;line-height:1.55;color:#1e293b;word-break:break-word}img{max-width:100%;height:auto}</style>' + m.body;
      box.appendChild(fr);
    } else {
      var pr = document.createElement('pre'); pr.textContent = m.body; box.appendChild(pr);
    }
    FM.classList.add('open');
    FM.setAttribute('aria-hidden', 'false');
    document.documentElement.style.overflow = 'hidden';
  }

  wrap.addEventListener('click', function(e){
    var b = e.target.closest('.mc-full'); if (!b) return;
    var i = parseInt(b.dataset.i, 10);
    var bkRow = b.closest('.bk-row');
    var m = bkRow
      ? (rowMails[bkRow.dataset.idx] || [])[i]
      : (mails[b.closest('.otp-pane').dataset.pane] || [])[i];
    if (m) openFM(m);
  });

  /* ── keep page state (tab, inputs, results) across leaving / reloading ── */
  var STORE_KEY = 'otpPageState.v1', STORE_TTL = 24 * 60 * 60 * 1000, saveTimer = null, restoring = true;

  function saveState(){
    if (restoring) return;
    var st = { t: Date.now(), tab: (qs('.otp-tabs button.on') || {dataset:{}}).dataset.tab || 'hotmail',
               panes: {}, mails: mails, bulk: bulkAccounts, rowMails: rowMails };
    qsa('.otp-pane').forEach(function(p){
      st.panes[p.dataset.pane] = { v: qs('.otp-input', p).value, h: qs('.otp-out', p).innerHTML };
    });
    try{
      localStorage.setItem(STORE_KEY, JSON.stringify(st));
    } catch(e){
      try{ st.mails = {}; st.rowMails = {}; localStorage.setItem(STORE_KEY, JSON.stringify(st)); } catch(x){}
    }
  }
  function saveSoon(){ clearTimeout(saveTimer); saveTimer = setTimeout(saveState, 400); }

  function restoreState(){
    var st = null;
    try{ st = JSON.parse(localStorage.getItem(STORE_KEY) || 'null'); } catch(e){}
    if (!st || !st.panes || (Date.now() - (st.t || 0)) > STORE_TTL){ restoring = false; return; }
    qsa('.otp-pane').forEach(function(p){
      var d = st.panes[p.dataset.pane]; if (!d) return;
      var f = qs('form', p);
      f.elements.data.value = d.v || '';
      syncMail(f);
      qs('.otp-out', p).innerHTML = d.h || '';
    });
    mails = st.mails || {};
    bulkAccounts = st.bulk || {};
    rowMails = st.rowMails || {};
    // a refresh that was running when the page closed must not stay stuck
    qsa('.bk-ref.spin').forEach(function(b){ b.classList.remove('spin'); });
    qsa('.bk-ref:disabled, .bk-all:disabled').forEach(function(b){ b.disabled = false; });
    restoring = false;
    if (st.tab) setTab(st.tab);   // also refreshes the TOTP code when that tab is shown
  }

  restoreState();
  restoring = false;

  qsa('.otp-input').forEach(function(i){ i.addEventListener('input', saveSoon); });
  wrap.addEventListener('click', function(){ setTimeout(saveSoon, 60); });
  new MutationObserver(function(recs){
    for (var i = 0; i < recs.length; i++){
      var n = recs[i].target; if (n.nodeType === 3) n = n.parentNode;
      if (!(n && n.closest && n.closest('[data-totp]'))){ saveSoon(); return; }  // ignore countdown ticks
    }
  }).observe(wrap, { childList: true, subtree: true, characterData: true });
  document.addEventListener('visibilitychange', function(){ if (document.visibilityState === 'hidden') saveState(); });
  window.addEventListener('pagehide', saveState);
  window.addEventListener('pageshow', function(ev){ if (ev.persisted && qs('.otp-pane[data-pane="totp"]:not([hidden]) [data-totp]')) run('totp', true); });

})();
"""


def render_page(tab: str, csrf: str) -> str:
    o = [PAGE_HEAD]
    o.append('\n<div class="otp-wrap" id="otpWrap" data-csrf="%s">\n' % e(csrf))

    # hero
    o.append(
        '\n  <!-- hero -->\n  <div class="otp-hero">\n'
        '    <div class="hb">%s</div>\n'
        '    <div><h2>Read OTP</h2><p>Fast &amp; simple &mdash; no key required.</p></div>\n'
        '  </div>\n' % icon('key')
    )

    # tabs
    o.append('\n  <!-- tabs -->\n  <div class="otp-tabs" role="tablist" aria-label="OTP method">\n')
    for k in TABS:
        p = PANES[k]
        on = tab == k
        o.append(
            '    <button type="button" role="tab" data-tab="%s" class="%s" aria-selected="%s">\n'
            '      %s<span>%s</span>\n    </button>\n'
            % (k, 'on' if on else '', 'true' if on else 'false', icon(p['icon']), e(p['tab']))
        )
    o.append('  </div>\n')

    # panes
    o.append('\n  <!-- panes -->\n')
    for k in TABS:
        p = PANES[k]
        if p['multi']:
            label = 'Account data'
        elif k == 'totp':
            label = '2FA secret key'
        elif k == 'roundcube':
            label = 'Account data'
        else:
            label = 'Email address'

        o.append('  <div class="otp-pane" data-pane="%s"%s>\n' % (k, '' if tab == k else ' hidden'))
        o.append('    <div class="otp-card">\n')
        o.append('      <h3><span class="ic">%s</span>%s</h3>\n' % (icon(p['icon']), e(p['title'])))
        o.append('      <p class="hint">%s</p>\n' % e(p['hint']))
        o.append('      <form class="otp-form" data-tab="%s" autocomplete="off" novalidate>\n' % k)

        # toolbar
        o.append(
            '        <div class="otp-tools">\n'
            '          <span class="tl">%s</span>\n'
            '          <span class="tb">\n'
            '            <button type="button" class="tbtn" data-act="paste">\n'
            '              %s\n              <span>Paste</span>\n            </button>\n'
            '            <button type="button" class="tbtn" data-act="clean">\n'
            '              %s\n              <span>Clear</span>\n            </button>\n'
            '          </span>\n        </div>\n' % (label, otp_svg(PASTE_SVG), otp_svg(CLEAR_SVG))
        )

        # input
        if p['multi']:
            o.append('        <textarea class="otp-input" name="data" rows="6" spellcheck="false" placeholder="%s"></textarea>\n' % e(p['ph']))
        else:
            o.append('        <input class="otp-input" type="text" name="data" spellcheck="false" autocapitalize="off" placeholder="%s">\n' % e(p['ph']))

        # format hint / email chip
        o.append('        <div class="otp-format">%s<span>Format: %s</span></div>\n' % (icon('shield'), p['fmt']))
        if p['mailbox']:
            o.append(
                '        <div class="otp-mail" hidden>\n'
                '          <span class="lbl">Email</span><b class="mv"></b>\n'
                '          <button type="button" class="mcp" data-code="" aria-label="Copy email">%s</button>\n'
                '        </div>\n' % icon('copy')
            )

        o.append(
            '        <button type="submit" class="otp-go" data-label="%s" data-busy="%s">\n'
            '          %s<span>%s</span>\n        </button>\n'
            '      </form>\n' % (e(p['btn']), e(p['busy']), icon('send'), e(p['btn']))
        )

        o.append(
            '      <div class="otp-info">\n        <h4>%s Instructions</h4>\n        <ul>%s</ul>\n      </div>\n'
            % (icon('shield'), ''.join('<li>%s</li>' % t for t in p['tips']))
        )
        o.append('    </div>\n    <div class="otp-out" aria-live="polite"></div>\n  </div>\n')

    o.append('\n</div><!-- /otp-wrap -->\n\n<script>')
    o.append(PAGE_JS)
    o.append('</script>\n</body>\n</html>\n')
    return ''.join(o)


# ═══ Route (page + AJAX handler) ═══
def _json(payload: dict, status: int = 200) -> Response:
    resp = Response(json.dumps(payload, ensure_ascii=False), status=status,
                    mimetype='application/json')
    resp.headers['Content-Type'] = 'application/json; charset=utf-8'
    resp.headers['Cache-Control'] = 'no-store'
    return resp


@app.route('/', methods=['GET', 'POST'])
@app.route('/otp_page', methods=['GET', 'POST'])
def index():
    if not session.get('csrf'):
        session['csrf'] = secrets.token_hex(16)

    # ═══ AJAX handler ═══
    if request.method == 'POST' and 'ajax' in request.form:
        if not hmac.compare_digest(session['csrf'], request.form.get('csrf', '')):
            return _json({'html': '<div class="otp-err">Session expired. Reload the page.</div>',
                          'mails': []}, 403)

        if not rate_ok():
            return _json({'html': '<div class="otp-err">Too many requests. Wait a minute and try again.</div>',
                          'mails': []}, 429)

        valid_tabs = ('hotmail', 'email', 'totp', 'roundcube')
        t = request.form.get('tab', '')
        if t not in valid_tabs:
            t = 'hotmail'

        # ── single-account refresh of one row from a bulk hotmail read ──
        if t == 'hotmail' and request.form.get('refresh_line'):
            line = request.form.get('data', '')
            acc = fetch_hotmail_account(line)
            return _json({'ok': acc['ok'], 'bodyHtml': _bk_body_html(acc)})

        # ── "See all": every inbox message for ONE bulk-row account ──
        if t == 'hotmail' and request.form.get('list_all'):
            line = request.form.get('data', '')
            if parse_hotmail_line(line) is None:
                return _json({'ok': False, 'html': '<div class="otp-err">Invalid account line.</div>', 'mails': []})

            parsed = parse_hotmail_line(line)
            if parsed is None:
                return _json({'ok': False, 'html': '<div class="otp-err">Invalid account line.</div>', 'mails': []})
            res = dv_call(parsed[0], parsed[1], parsed[2])
            base = {'err': '', 'apiErr': '', 'messages': [], 'found': None, 'totp': None, 'empty': False}
            r = otp_parse_response(base, res)
            if r['apiErr']:
                return _json({'ok': False, 'html': '<div class="otp-err">%s</div>' % e(r['apiErr']), 'mails': []})

            msgs = [m for m in r['messages'][:15] if isinstance(m, dict)]
            mails = []
            for m in msgs:
                body, is_html = otp_mail_body(m)
                mails.append({
                    'subject': str(m.get('subject') or '(no subject)'),
                    'from':    str(m.get('from') or ''),
                    'date':    bd_time(m.get('date')),
                    'body':    body,
                    'html':    is_html,
                })
            return _json({'ok': True, 'html': _messages_cards_html(msgs), 'mails': mails})

        # ── bulk hotmail/outlook read: every pasted line is its own account ──
        if t == 'hotmail':
            accounts = otp_run_bulk(request.form.get('data', ''))
            return _json({
                'html': otp_bulk_html(accounts),
                'accounts': [{'idx': a['idx'], 'line': a['line']} for a in accounts],
            })

        r = otp_run(t, request.form.get('data', ''))

        mails = []
        for m in r['messages'][:15]:
            if not isinstance(m, dict):
                continue
            body, is_html = otp_mail_body(m)
            mails.append({
                'subject': str(m.get('subject') or '(no subject)'),
                'from':    str(m.get('from') or ''),
                'date':    bd_time(m.get('date')),
                'body':    body,
                'html':    is_html,
            })
        return _json({'html': otp_out_html(r), 'mails': mails})

    # ═══ Page ═══
    tab = request.args.get('tab', '')
    if tab not in TABS:
        tab = 'hotmail'
    return Response(render_page(tab, session['csrf']), mimetype='text/html')


if __name__ == '__main__':
    # Hosting panels (Pterodactyl / Wispbyte etc.) give each server its own port
    port = int(os.environ.get('SERVER_PORT') or os.environ.get('PORT') or 5000)
    print('Starting on 0.0.0.0:%d' % port, flush=True)
    app.run(host='0.0.0.0', port=port, debug=False)
