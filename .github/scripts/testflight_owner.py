#!/usr/bin/env python3
"""TestFlight for the owner of the business: view-only access through an invitation link (standard library only).

  python3 testflight_owner.py check APPS     reads App Store Connect and reports; changes nothing.
  python3 testflight_owner.py send  APPS     makes it happen for each app (safe to run again):
        test information and the review contact (only the empty fields are filled, nothing you wrote is overwritten),
        the external group «Owner» with an invitation link that lets in only a few people (LINK_LIMIT, 5 by default),
        the newest installable build in it, and the build sent to TestFlight App Review. The link works once Apple
        has approved the build. The link is printed only locked (LINK-SEALED|...), never in plain text.

APPS: bundle IDs, or suffixes joined to BUNDLE_PREFIX, separated by commas.

The owner gets TestFlight only: he is not a user of your App Store Connect account, sees no code and no settings, and can
only install the build and send notes (Share Beta Feedback) to the feedback email.

From the environment (GitHub secrets; this repository may be public, so nothing personal is ever written in a file or in a log):
  ASC_KEY_ID, ASC_ISSUER_ID, ASC_KEY_FILE  the App Store Connect API key (never printed)
  TF_CONTACT     optional: four lines or parts split by |: first name, last name, mobile (+966...), email — the review
                 contact and the address that receives the owner's notes
  CONTACT_FROM   optional: bundle ID of another app of yours whose review contact is already complete; used when there is no TF_CONTACT
  OWNER_EMAILS   optional: emails to invite directly as well (one per line, or separated by commas)
  TF_DEMO_USER, TF_DEMO_PASS   optional: a demo sign-in for Apple's reviewers, if the app asks for a login
  LINK_LIMIT     optional: how many people the link lets in (default 5)
  BUNDLE_PREFIX  optional, for suffixes (for example com.whyroasteryco)
"""

import base64
import hashlib
import json
import os
import re
import secrets
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

API = "https://api.appstoreconnect.apple.com/v1/"
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
     0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def _dbl(A):
    X, Y, Z = A
    if not Z or not Y:
        return (0, 1, 0)
    YY = Y * Y % P
    S = 4 * X * YY % P
    ZZ = Z * Z % P
    M = 3 * (X - ZZ) * (X + ZZ) % P
    X3 = (M * M - 2 * S) % P
    return (X3, (M * (S - X3) - 8 * YY * YY) % P, 2 * Y * Z % P)


def _add(A, B):
    if not A[2]:
        return B
    if not B[2]:
        return A
    X1, Y1, Z1 = A
    X2, Y2, Z2 = B
    Z1Z1, Z2Z2 = Z1 * Z1 % P, Z2 * Z2 % P
    U1, U2 = X1 * Z2Z2 % P, X2 * Z1Z1 % P
    S1, S2 = Y1 * Z2 * Z2Z2 % P, Y2 * Z1 * Z1Z1 % P
    if U1 == U2:
        return _dbl(A) if S1 == S2 else (0, 1, 0)
    H, R = (U2 - U1) % P, (S2 - S1) % P
    HH = H * H % P
    HHH, V = H * HH % P, U1 * HH % P
    X3 = (R * R - HHH - 2 * V) % P
    return (X3, (R * (V - X3) - S1 * HHH) % P, H * Z1 * Z2 % P)


def _mul(k):
    R, Q = (0, 1, 0), (G[0], G[1], 1)
    for b in bin(k)[2:]:
        R = _dbl(R)
        if b == "1":
            R = _add(R, Q)
    zi = pow(R[2], -1, P)
    return (R[0] * zi * zi % P, R[1] * zi * zi * zi % P)


def b64u(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode("ascii")


def private_number(pem):
    """The secret number of an Apple .p8 key (PKCS#8, P-256)."""
    body = re.sub(r"-----[^-]+-----|\s", "", pem)
    der = base64.b64decode(body)
    at = der.find(b"\x02\x01\x01\x04\x20")   # ECPrivateKey: version 1, then the 32-byte secret
    if at < 0:
        raise SystemExit("ASC_KEY_P8 does not look like an App Store Connect key (.p8)")
    return int.from_bytes(der[at + 5:at + 37], "big")


def token():
    kid, iss = os.environ["ASC_KEY_ID"], os.environ["ASC_ISSUER_ID"]
    d = private_number(open(os.environ["ASC_KEY_FILE"], encoding="utf-8").read())
    head = b64u(json.dumps({"alg": "ES256", "kid": kid, "typ": "JWT"}).encode())
    now = int(time.time())
    body = b64u(json.dumps({"iss": iss, "iat": now, "exp": now + 1000, "aud": "appstoreconnect-v1"}).encode())
    msg = ("%s.%s" % (head, body)).encode()
    z = int.from_bytes(hashlib.sha256(msg).digest(), "big")
    while True:
        k = secrets.randbelow(N - 1) + 1
        r = _mul(k)[0] % N
        s = pow(k, -1, N) * (z + r * d) % N
        if r and s:
            return "%s.%s" % (msg.decode(), b64u(r.to_bytes(32, "big") + s.to_bytes(32, "big")))


import subprocess
import tempfile

GROUP = os.environ.get("OWNER_GROUP") or "Owner"
LINK_LIMIT = int(os.environ.get("LINK_LIMIT") or 5)      # how many people the invitation link lets in
# The invitation link is locked with this public key before it is printed: the log of a public repository is public,
# and only the holder of the private key (Claude, for the owner of the apps) can open the lock.
SEAL_PUBLIC_KEY = """-----BEGIN PUBLIC KEY-----
MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAsLDkzrXOAkxpCM5kn/CT
4ry6s9WMnJoW4aydqGCHpcOQvLsIoy/4cmtPqlGdSQbaEXXtVeSQ6YsQeHHZ+Jks
sPfzT+aJQqjvkaoPYmaWBpFQslj9TNOBFjIYyf5qvP3VAZLe8WGpzB2GpzlJNIEs
X5sOGSSk+Ml16sLO2tqspiuPxWxMKcO8pcWZyRmfQJTedCJRI1GNHbzuHacThMYd
UIoe/MrMqUYgntEwjgwJMUu03FFmiIliD832dQriXKB57B4Cn7WErLSnOgWUpPel
Cys0u6xVNcNJMXmpcgtOHrLKppUG1/Y/+E0TkaS9ici5jQumLggjb7Oku8uwul3b
pQIDAQAB
-----END PUBLIC KEY-----
"""

DESCRIPTION = ("نسخة تجريبية لمعاينة التطبيق قبل الإطلاق. تصفّح الشاشات، وإذا عندك ملاحظة أو تعديل أرسله من داخل TestFlight "
               "(Share Beta Feedback).\n"
               "A preview build to look at the app before launch. Browse the screens, and send any note or change from inside "
               "TestFlight (Share Beta Feedback).")
WHAT_TO_TEST = ("تصفّح التطبيق وجرّب شاشاته. إذا عندك أي ملاحظة: صوّر الشاشة، واضغط Share Beta Feedback، واكتب الملاحظة.\n"
                "Look through the app and its screens. For any note: take a screenshot, tap Share Beta Feedback and write it.")
NOTES = ("This is the business's own staff app, sent to its owner to look at (view only). Sign-in is for the business's own "
         "staff accounts; demo sign-in details are in the fields above when they are needed. "
         "Please do not place real orders or change real data.")

EMAIL = re.compile(r"[\w.+-]+@[\w-]+(?:\.[\w-]+)+")


class Fail(Exception):
    """Something stops one app (the others still run)."""


class Api(Exception):
    def __init__(self, code, path, text):
        Exception.__init__(self, "%s %s" % (code, path))
        self.code, self.path = code, path
        try:
            e = json.loads(text)["errors"][0]
            text = "%s — %s" % (e.get("title", ""), e.get("detail", ""))
        except Exception:
            pass
        self.text = scrub(text, 400)


def scrub(text, n=300):
    """Whatever Apple says may repeat an email: never let one reach the (possibly public) log."""
    return EMAIL.sub("***@***", str(text))[:n]


def die(msg):
    print("::error::" + msg)
    sys.exit(1)


def call(tok, path, body=None, method=None):
    """One App Store Connect request; {} for an empty answer. Raises Api for anything but success."""
    data = json.dumps(body).encode() if body is not None else None
    for attempt in range(4):
        req = urllib.request.Request(API + path, data=data, method=method or ("POST" if body is not None else "GET"),
                                     headers={"Authorization": "Bearer " + tok, "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=40) as r:
                raw = r.read()
                return json.loads(raw) if raw else {}
        except urllib.error.HTTPError as e:
            text = e.read().decode("utf-8", "replace")
            if e.code in (429, 500, 502, 503, 504) and attempt < 3:
                time.sleep(4 * (attempt + 1))
                continue
            if e.code == 401:
                die("App Store Connect refused the key (401): check the secrets ASC_KEY_ID, ASC_ISSUER_ID and ASC_KEY_P8")
            raise Api(e.code, path.split("?")[0], text)
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            if attempt < 3:
                time.sleep(4 * (attempt + 1))
                continue
            raise Api(0, path.split("?")[0], "network problem: %s" % e)


def attrs(x):
    return (x or {}).get("attributes") or {}


def blank(v):
    return not (v or "").strip()


# ---------------------------------------------------------------------------------------------------------- reading

def find_app(tok, bundle):
    r = call(tok, "apps?filter[bundleId]=%s&limit=50" % urllib.parse.quote(bundle))
    for x in r.get("data", []):
        if attrs(x).get("bundleId") == bundle:
            return x
    return None


def list_builds(tok, aid):
    r = call(tok, "builds?filter[app]=%s&sort=-uploadedDate&limit=10&include=preReleaseVersion" % aid)
    pre = {x["id"]: attrs(x).get("version") for x in r.get("included", []) if x.get("type") == "preReleaseVersions"}
    out = []
    for b in r.get("data", []):
        a = attrs(b)
        pid = (((b.get("relationships") or {}).get("preReleaseVersion") or {}).get("data") or {}).get("id")
        out.append({"id": b["id"], "build": a.get("version"), "short": pre.get(pid), "state": a.get("processingState"),
                    "expired": bool(a.get("expired")), "audience": a.get("buildAudienceType"),
                    "crypto": a.get("usesNonExemptEncryption"), "uploaded": (a.get("uploadedDate") or "")[:10]})
    return out


def label(b):
    return "%s (%s)" % (b.get("short") or "?", b.get("build"))


def usable(b):
    return b["state"] == "VALID" and not b["expired"]


def beta_detail(tok, bid):
    try:
        return call(tok, "builds/%s/buildBetaDetail" % bid).get("data") or {}
    except Api:
        return {}


def tester_stats(tok, gid):
    """(how many testers, how many in each state) of a group; (None, {}) if Apple will not say."""
    try:
        r = call(tok, "betaGroups/%s/betaTesters?limit=200" % gid)
    except Api:
        return None, {}
    states = {}
    for x in r.get("data", []):
        k = attrs(x).get("state") or "?"
        states[k] = states.get(k, 0) + 1
    total = ((r.get("meta") or {}).get("paging") or {}).get("total")
    return (total if total is not None else len(r.get("data", []))), states


def review_state(tok, bid):
    """Where the build stands with TestFlight App Review: (review state or None, external build state or None)."""
    try:
        cur = (call(tok, "builds/%s/betaAppReviewSubmission" % bid) or {}).get("data")
    except Api as e:
        if e.code != 404:
            raise
        cur = None
    return (attrs(cur).get("betaReviewState") if cur else None), attrs(beta_detail(tok, bid)).get("externalBuildState")


def gather(tok, app):
    aid = app["id"]
    st = {"id": aid, "name": attrs(app).get("name") or "?", "loc": attrs(app).get("primaryLocale") or "en-US",
          "bundle": attrs(app).get("bundleId")}
    st["builds"] = list_builds(tok, aid)
    st["groups"] = []
    for g in call(tok, "apps/%s/betaGroups?limit=200" % aid).get("data", []):
        a = attrs(g)
        n, states = tester_stats(tok, g["id"])
        st["groups"].append({"id": g["id"], "name": a.get("name"), "internal": bool(a.get("isInternalGroup")),
                             "link": bool(a.get("publicLinkEnabled")),
                             "limit": a.get("publicLinkLimit") if a.get("publicLinkLimitEnabled") else None,
                             "testers": n, "states": states})
    st["locs"] = call(tok, "apps/%s/betaAppLocalizations?limit=50" % aid).get("data", [])
    st["review"] = call(tok, "apps/%s/betaAppReviewDetail" % aid).get("data") or {}
    fit = [b for b in st["builds"] if usable(b) and b["audience"] != "INTERNAL_ONLY"]
    st["fit"] = fit[0] if fit else None
    st["beta"] = review_state(tok, fit[0]["id"]) if fit else (None, None)
    return st


def contact_complete(rd):
    a = attrs(rd)
    return all(not blank(a.get(k)) for k in ("contactFirstName", "contactLastName", "contactPhone", "contactEmail"))


def test_info_complete(st):
    return bool(st["locs"]) and all(not blank(attrs(x).get("description")) and not blank(attrs(x).get("feedbackEmail"))
                                    for x in st["locs"])


def issues(st):
    """What stands between this app and an external tester, in plain words (empty = nothing in the way)."""
    out = []
    good = [b for b in st["builds"] if usable(b)]
    if not good:
        out.append("no ready build yet")
    elif all(b["audience"] == "INTERNAL_ONLY" for b in good):
        out.append("every ready build is internal-only: build it again with internal_only turned OFF")
    else:
        pick = [b for b in good if b["audience"] != "INTERNAL_ONLY"][0]
        if pick["crypto"] is None:
            out.append("export compliance is not answered for build %s" % label(pick))
    return out


# ------------------------------------------------------------------------------------------------- invitation link

def seal(text):
    """text locked with SEAL_PUBLIC_KEY (RSA-OAEP, through openssl), as one line of base64; None if it cannot be done."""
    try:
        with tempfile.TemporaryDirectory() as d:
            kf = os.path.join(d, "k.pem")
            with open(kf, "w") as f:
                f.write(SEAL_PUBLIC_KEY)
            p = subprocess.run(["openssl", "pkeyutl", "-encrypt", "-pubin", "-inkey", kf, "-pkeyopt", "rsa_padding_mode:oaep",
                                "-pkeyopt", "rsa_oaep_md:sha256", "-pkeyopt", "rsa_mgf1_md:sha256"],
                               input=text.encode(), capture_output=True, timeout=30)
        return base64.b64encode(p.stdout).decode() if p.returncode == 0 and p.stdout else None
    except (OSError, subprocess.SubprocessError):
        return None


def group_link(tok, gid, tries=6):
    """The group's public link (Apple may need a moment to give it), or None if the link is off."""
    for i in range(tries):
        a = attrs(call(tok, "betaGroups/" + gid).get("data"))
        if not a.get("publicLinkEnabled"):
            return None
        if a.get("publicLink"):
            return a["publicLink"]
        time.sleep(5)
    return None


def emit_link(tok, name, bundle, gid):
    """Print the invitation link, but only locked: LINK-SEALED|bundle|name|code. True if there is a link."""
    link = group_link(tok, gid)
    if not link:
        print("   (this group has no public link: it is OFF in App Store Connect → TestFlight → «%s»)" % GROUP)
        return False
    print("::add-mask::" + link)
    sealed = seal(link)
    if sealed:
        print("   LINK-SEALED|%s|%s|%s" % (bundle, name, sealed))
    else:
        print("::warning::could not lock the invitation link here; copy it from App Store Connect → TestFlight → «%s» → Public Link" % GROUP)
    return True


# ------------------------------------------------------------------------------------------------------------ check

def show(st, cfg):
    print("== %s — %s" % (st["name"], st["bundle"]))
    for b in st["builds"][:5]:
        flags = []
        if b["state"] != "VALID":
            flags.append(str(b["state"]))
        if b["expired"]:
            flags.append("expired")
        if b["audience"] == "INTERNAL_ONLY":
            flags.append("INTERNAL-ONLY: cannot go to an external group")
        if b["crypto"] is None:
            flags.append("export compliance not answered")
        print("   build %-14s uploaded %s%s" % (label(b), b["uploaded"], " — " + ", ".join(flags) if flags else ""))
    if not st["builds"]:
        print("   no builds")
    for g in st["groups"]:
        mix = ", ".join("%s %d" % kv for kv in sorted(g["states"].items()))
        print("   group «%s»: %s, testers: %s%s, public link: %s" % (g["name"], "internal" if g["internal"] else "external",
                                                                 "?" if g["testers"] is None else g["testers"],
                                                                 " (%s)" % mix if mix else "",
                                                                 ("on, limit %s" % (g["limit"] or "none")) if g["link"] else "off"))
    if st["fit"]:
        print("   newest installable build %s: TestFlight App Review: %s; external state: %s" % (
            label(st["fit"]), st["beta"][0] or "not sent", st["beta"][1] or "?"))
    print("   test information: %s; review contact: %s" % ("complete" if test_info_complete(st) else "incomplete",
                                                          "complete" if contact_complete(st["review"]) else "incomplete"))
    for i in issues(st):
        print("   ::warning:: " + i)


def check(apps, cfg):
    print("secrets here: OWNER_EMAILS %s; TF_CONTACT %s; demo sign-in %s" % (
        "%d address(es)" % len(cfg["emails"]) if cfg["emails"] else "none (link only)",
        ("complete (taken from %s)" % cfg["contact_from"] if cfg["contact_from"] else "complete") if cfg["contact"] else "MISSING or incomplete",
        "set" if cfg["demo"] else "not set"))
    rows, bad = [], 0
    for bundle in apps:
        tok = token()
        app = find_app(tok, bundle)
        if not app:
            print("::error::No app with the Bundle ID %s in App Store Connect." % bundle)
            rows.append("| %s | غير موجود في App Store Connect | |" % bundle)
            bad += 1
            continue
        st = gather(tok, app)
        show(st, cfg)
        for g in st["groups"]:
            if g["name"] == GROUP and not g["internal"] and g["link"]:
                emit_link(tok, st["name"], bundle, g["id"])
        todo = issues(st)
        rev = ("مراجعة Apple: %s" % (st["beta"][0] or "لم تُرسل")) if st["fit"] else ""
        rows.append("| %s | %s | %s |" % (st["name"], st["fit"] and label(st["fit"]) or "—", "؛ ".join(todo) or ("جاهز · " + rev)))
    summary(["## فحص TestFlight للمالك", "", "- بيانات التواصل مع Apple: %s" % ("موجودة" if cfg["contact"] else "ناقصة"),
             "", "| التطبيق | أحدث بناء | الحالة |", "|---|---|---|"] + rows)
    return bad


# ------------------------------------------------------------------------------------------------------------- send

def ensure_test_info(tok, st, email):
    """Test Information: only the empty fields are filled (what you wrote yourself stays)."""
    aid = st["id"]
    if not st["locs"]:
        if not email:
            raise Fail("test information is empty and there is no contact for the feedback email (secret TF_CONTACT, or CONTACT_FROM)")
        call(tok, "betaAppLocalizations", {"data": {"type": "betaAppLocalizations",
             "attributes": {"locale": st["loc"], "description": DESCRIPTION, "feedbackEmail": email},
             "relationships": {"app": {"data": {"type": "apps", "id": aid}}}}})
        print("   test information created")
        return
    for x in st["locs"]:
        a, patch = attrs(x), {}
        if blank(a.get("description")):
            patch["description"] = DESCRIPTION
        if blank(a.get("feedbackEmail")):
            if not email:
                raise Fail("the feedback email is empty and there is no contact for it (secret TF_CONTACT, or CONTACT_FROM)")
            patch["feedbackEmail"] = email
        if patch:
            call(tok, "betaAppLocalizations/" + x["id"], {"data": {"type": "betaAppLocalizations", "id": x["id"], "attributes": patch}}, method="PATCH")
            print("   test information filled:", ", ".join(sorted(patch)))


def ensure_review_detail(tok, st, cfg):
    rd = st["review"]
    if not rd.get("id"):
        raise Fail("App Store Connect gave no review details for this app")
    a, patch = attrs(rd), {}
    if cfg["contact"]:
        first, last, phone, email = cfg["contact"]
        for k, v in (("contactFirstName", first), ("contactLastName", last), ("contactPhone", phone), ("contactEmail", email)):
            if blank(a.get(k)):
                patch[k] = v
    if cfg["demo"]:
        patch.update({"demoAccountRequired": True, "demoAccountName": cfg["demo"][0], "demoAccountPassword": cfg["demo"][1]})
    if blank(a.get("notes")):
        patch["notes"] = NOTES
    if patch:
        call(tok, "betaAppReviewDetails/" + rd["id"], {"data": {"type": "betaAppReviewDetails", "id": rd["id"], "attributes": patch}}, method="PATCH")
        print("   review details saved:", ", ".join(sorted(k for k in patch if k != "demoAccountPassword")))
    merged = dict(a)
    merged.update(patch)
    if not contact_complete({"attributes": merged}):
        raise Fail("the review contact is incomplete and there is no TF_CONTACT secret (first name | last name | mobile | email) "
                   "or CONTACT_FROM app to take it from")


def ensure_what_to_test(tok, loc, bid):
    have = call(tok, "builds/%s/betaBuildLocalizations?limit=50" % bid).get("data", [])
    if not have:
        call(tok, "betaBuildLocalizations", {"data": {"type": "betaBuildLocalizations",
             "attributes": {"locale": loc, "whatsNew": WHAT_TO_TEST},
             "relationships": {"build": {"data": {"type": "builds", "id": bid}}}}})
        return
    for x in have:
        if blank(attrs(x).get("whatsNew")):
            call(tok, "betaBuildLocalizations/" + x["id"], {"data": {"type": "betaBuildLocalizations", "id": x["id"],
                 "attributes": {"whatsNew": WHAT_TO_TEST}}}, method="PATCH")


def ensure_group(tok, st):
    for g in st["groups"]:
        if not g["internal"] and g["name"] == GROUP:
            return g["id"], False
    g = call(tok, "betaGroups", {"data": {"type": "betaGroups",
             "attributes": {"name": GROUP, "feedbackEnabled": True, "publicLinkEnabled": True,
                            "publicLinkLimitEnabled": True, "publicLinkLimit": LINK_LIMIT},
             "relationships": {"app": {"data": {"type": "apps", "id": st["id"]}}}}})["data"]
    print("   made the external group «%s» with an invitation link (up to %d people)" % (GROUP, LINK_LIMIT))
    return g["id"], True


def ensure_build_in_group(tok, gid, bid):
    try:
        call(tok, "betaGroups/%s/relationships/builds" % gid, {"data": [{"type": "builds", "id": bid}]})
    except Api as e:
        if e.code != 409:
            raise
        print("   (adding the build said: %s)" % e.text)
    ids = [x["id"] for x in call(tok, "betaGroups/%s/builds?limit=200" % gid).get("data", [])]
    if bid not in ids:
        raise Fail("could not put the build in the group «%s»" % GROUP)


def ensure_testers(tok, gid, emails):
    members = call(tok, "betaGroups/%s/betaTesters?limit=200" % gid).get("data", [])
    have = {attrs(m).get("email", "").lower() for m in members}
    for i, e in enumerate(emails, 1):
        if e.lower() in have:
            print("   tester #%d: already in the group" % i)
            continue
        found = [x for x in call(tok, "betaTesters?filter[email]=%s&limit=5" % urllib.parse.quote(e)).get("data", [])
                 if attrs(x).get("email", "").lower() == e.lower()]
        if found:
            call(tok, "betaGroups/%s/relationships/betaTesters" % gid, {"data": [{"type": "betaTesters", "id": found[0]["id"]}]})
            print("   tester #%d: existing tester added to the group" % i)
        else:
            call(tok, "betaTesters", {"data": {"type": "betaTesters", "attributes": {"email": e},
                 "relationships": {"betaGroups": {"data": [{"type": "betaGroups", "id": gid}]}}}})
            print("   tester #%d: new tester added to the group" % i)


def submit_for_review(tok, bid):
    """TestFlight App Review (the first build of an app takes about a day). Returns (state, sent_now)."""
    try:
        cur = call(tok, "builds/%s/betaAppReviewSubmission" % bid).get("data")
    except Api as e:
        if e.code != 404:
            raise
        cur = None
    if cur:
        return attrs(cur).get("betaReviewState"), False
    r = call(tok, "betaAppReviewSubmissions", {"data": {"type": "betaAppReviewSubmissions",
             "relationships": {"build": {"data": {"type": "builds", "id": bid}}}}})
    return attrs(r.get("data")).get("betaReviewState") or "WAITING_FOR_REVIEW", True


def invite_waiting(tok, aid, gid, emails):
    """Once Apple approved the build: an invitation to each owner who has not been invited yet."""
    sent = 0
    mine = {e.lower() for e in emails}
    for m in call(tok, "betaGroups/%s/betaTesters?limit=200" % gid).get("data", []):
        a = attrs(m)
        if a.get("email", "").lower() in mine and a.get("state") in (None, "NOT_INVITED"):
            try:
                call(tok, "betaTesterInvitations", {"data": {"type": "betaTesterInvitations", "relationships": {
                     "app": {"data": {"type": "apps", "id": aid}}, "betaTester": {"data": {"type": "betaTesters", "id": m["id"]}}}}})
                sent += 1
            except Api as e:
                print("   (invitation not sent yet: %s)" % e.text)
    return sent


def send_app(bundle, cfg):
    tok = token()
    app = find_app(tok, bundle)
    if not app:
        raise Fail("no app with the Bundle ID %s in App Store Connect (create it there first)" % bundle)
    st = gather(tok, app)
    aid = st["id"]
    print("== %s — %s" % (st["name"], bundle))

    ready = [b for b in st["builds"] if usable(b)]
    fit = [b for b in ready if b["audience"] != "INTERNAL_ONLY"]
    if not fit:
        if ready:
            raise Fail("the newest ready build (%s) is internal-only, so only users of your App Store Connect account could "
                       "install it. Build it again with internal_only turned OFF, then run this again." % label(ready[0]))
        raise Fail("no ready build yet (Apple may still be processing it). Run this again in a while.")
    b = fit[0]
    if ready[0] is not b:
        print("::notice::a newer build (%s) is internal-only, so build %s is used" % (label(ready[0]), label(b)))
    if b["crypto"] is None:
        raise Fail("export compliance is not answered for build %s (answer it in App Store Connect → TestFlight, or set "
                   "ITSAppUsesNonExemptEncryption in the app)" % label(b))
    bid = b["id"]
    print("   build %s" % label(b))

    ensure_test_info(tok, st, cfg["contact"][3] if cfg["contact"] else None)
    ensure_review_detail(tok, st, cfg)
    ensure_what_to_test(tok, st["loc"], bid)
    bd = beta_detail(tok, bid)
    if bd and attrs(bd).get("autoNotifyEnabled") is False:
        try:
            call(tok, "buildBetaDetails/" + bd["id"], {"data": {"type": "buildBetaDetails", "id": bd["id"],
                 "attributes": {"autoNotifyEnabled": True}}}, method="PATCH")
        except Api as e:
            print("   (automatic notification not changed: %s)" % e.text)

    gid, _ = ensure_group(tok, st)
    ensure_build_in_group(tok, gid, bid)
    if cfg["emails"]:
        ensure_testers(tok, gid, cfg["emails"])
    has_link = emit_link(tok, st["name"], bundle, gid)
    state, fresh = submit_for_review(tok, bid)
    print("   TestFlight App Review: %s%s" % (state, " (sent now)" if fresh else ""))

    ext = attrs(beta_detail(tok, bid)).get("externalBuildState")
    invited = 0
    if cfg["emails"] and (state == "APPROVED" or ext == "IN_BETA_TESTING"):
        invited = invite_waiting(tok, aid, gid, cfg["emails"])
        if invited:
            print("   invitation sent to %d tester(s)" % invited)
    if state == "REJECTED":
        print("::warning::Apple's beta review REJECTED this build: open App Store Connect → TestFlight → the build to read why. "
              "A demo sign-in (secrets TF_DEMO_USER / TF_DEMO_PASS) is the usual fix for apps that ask for a login.")
    return {"name": st["name"], "build": label(b), "review": state, "external": ext, "invited": invited, "link": has_link}


def send(apps, cfg):
    rows, bad = [], 0
    for bundle in apps:
        try:
            r = send_app(bundle, cfg)
            rows.append("| %s | %s | %s | %s |" % (r["name"], r["build"], r["review"], r["external"] or "—"))
        except Fail as e:
            print("::error::%s: %s" % (bundle, e))
            rows.append("| %s | — | ❌ %s | |" % (bundle, scrub(e, 160)))
            bad += 1
        except Api as e:
            print("::error::%s: App Store Connect said %s for %s: %s" % (bundle, e.code, e.path, e.text))
            rows.append("| %s | — | ❌ %s | |" % (bundle, e.code))
            bad += 1
    summary(["## TestFlight للمالك (برابط دعوة)", "",
             "رابط الدعوة محجوب في السجل لأن المستودع عام، ويوصلك من Claude. لا يعمل الرابط إلا بعد موافقة Apple على البناء (غالباً خلال يوم).", "",
             "| التطبيق | البناء | مراجعة Apple | الحالة |", "|---|---|---|---|"] + rows)
    return bad


# ------------------------------------------------------------------------------------------------------------- main

def summary(lines):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")


def config():
    emails = []
    for e in re.split(r"[,;\s]+", os.environ.get("OWNER_EMAILS", "")):
        e = e.strip().lower()
        if e and EMAIL.fullmatch(e) and e not in emails:
            emails.append(e)
    parts = [x.strip() for x in re.split(r"[|\n]", os.environ.get("TF_CONTACT", "")) if x.strip()]
    contact = None
    if len(parts) >= 4 and "@" in parts[3]:
        first, last, phone, email = parts[:4]
        phone = re.sub(r"[\s-]", "", phone)
        if phone.startswith("05"):
            phone = "+966" + phone[1:]
        contact = (first, last, phone, email)
    du, dp = os.environ.get("TF_DEMO_USER", "").strip(), os.environ.get("TF_DEMO_PASS", "").strip()
    demo = (du, dp) if du and dp else None
    # whatever is personal is hidden from every later line of this run
    for v in emails + [x for x in (contact or ())[2:]] + list(demo or ()):
        if len(v) >= 4:
            print("::add-mask::" + v)
    return {"emails": emails, "contact": contact, "contact_from": None, "demo": demo}


def resolve_contact(cfg):
    """No TF_CONTACT secret in this repository: use the review contact you already gave Apple for another app of yours
    (the app named in CONTACT_FROM). Nothing is printed."""
    src = os.environ.get("CONTACT_FROM", "").strip()
    if cfg["contact"] or not src:
        return
    tok = token()
    app = find_app(tok, src)
    if not app:
        return
    rd = call(tok, "apps/%s/betaAppReviewDetail" % app["id"]).get("data") or {}
    if contact_complete(rd):
        a = attrs(rd)
        cfg["contact"] = (a["contactFirstName"], a["contactLastName"], a["contactPhone"], a["contactEmail"])
        cfg["contact_from"] = src
        for v in cfg["contact"][2:]:
            print("::add-mask::" + v)


def main(argv):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    mode = (argv[1] if len(argv) > 1 else os.environ.get("MODE", "check")).strip().lower()
    raw = argv[2] if len(argv) > 2 else os.environ.get("APPS", "")
    prefix = os.environ.get("BUNDLE_PREFIX", "").strip()
    apps = []
    for a in re.split(r"[,\s]+", raw):
        if a.strip():
            ident = a.strip() if "." in a else ("%s.%s" % (prefix, a.strip()) if prefix else "")
            if not ident:
                die("«%s» is a suffix but BUNDLE_PREFIX is empty" % a)
            apps.append(ident)
    if mode not in ("check", "send") or not apps:
        sys.exit(__doc__)
    cfg = config()
    resolve_contact(cfg)
    bad = check(apps, cfg) if mode == "check" else send(apps, cfg)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
