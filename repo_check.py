# -*- coding: utf-8 -*-
"""
repo_check.py - GitHub 공개 소스 설치 전 안전 점검 도구

내려받은 코드는 절대 실행하지 않습니다. ZIP 을 메모리에서 열어 정적으로만 검사합니다.

사용 예:
    python repo_check.py https://github.com/owner/repo
    python repo_check.py owner/repo --ref v1.2.0
    python repo_check.py C:\\path\\to\\folder        (이미 받은 폴더)
    python repo_check.py C:\\path\\to\\source.zip    (이미 받은 zip)

외부 라이브러리 없이 Python 3.8+ 표준 라이브러리만 사용합니다.
종료 코드: 0=설치 가능, 1=조건부 설치/격리 환경, 2=설치 금지, 3=점검 실패
"""
import argparse
import bisect
import datetime as dt
import hashlib
import html
import io
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
import zipfile

VERSION = "1.0.0"

# ─────────────────────────────── 공통 ───────────────────────────────
SEV_ORDER = ["INFO", "LOW", "MEDIUM", "HIGH", "CRITICAL"]
SEV_KO = {"CRITICAL": "치명", "HIGH": "높음", "MEDIUM": "중간", "LOW": "낮음", "INFO": "정보"}
SEV_SCORE = {"CRITICAL": 40, "HIGH": 15, "MEDIUM": 5, "LOW": 1, "INFO": 0}
SEV_COLOR = {"CRITICAL": "\033[97;41m", "HIGH": "\033[91m", "MEDIUM": "\033[93m",
             "LOW": "\033[96m", "INFO": "\033[90m"}
RESET = "\033[0m"
RISK_POINTS = {"CRITICAL": 40, "HIGH": 12, "MEDIUM": 3, "LOW": 0.5, "INFO": 0}
META_POINTS = {"META_NEW_REPO": 10, "META_NEW_OWNER": 10, "META_FORK": 6, "META_LOW_STARS": 4,
               "META_STAR_SPIKE": 4, "META_ARCHIVED": 2, "META_STALE": 1, "META_NO_LICENSE": 1}

MAX_TEXT_SCAN = 5 * 1024 * 1024        # 이보다 큰 파일은 패턴 검사 생략
MAX_HASH_SIZE = 200 * 1024 * 1024
UA = "repo-check/" + VERSION

CODE_EXT = {".py", ".pyw", ".js", ".mjs", ".cjs", ".ts", ".jsx", ".tsx", ".sh", ".bash", ".zsh",
            ".ps1", ".psm1", ".psd1", ".bat", ".cmd", ".vbs", ".vbe", ".rb", ".php", ".pl", ".go",
            ".rs", ".java", ".kt", ".cs", ".c", ".cc", ".cpp", ".h", ".hpp", ".lua", ".swift",
            ".gradle", ".groovy", ".scala", ".r", ".ipynb", ".hta", ".wsf", ".jse", ".applescript"}
CODE_NAMES = {"makefile", "dockerfile", "rakefile", "gemfile", "jenkinsfile", "vagrantfile"}
DOC_EXT = {".md", ".rst", ".txt", ".adoc", ".markdown", ".org"}


def downgrade(sev):
    i = SEV_ORDER.index(sev)
    return SEV_ORDER[max(0, i - 1)]


def ext_of(path):
    base = path.rsplit("/", 1)[-1].lower()
    if base.endswith(".tar.gz"):
        return ".tar.gz"
    return os.path.splitext(base)[1]


def is_code_file(path):
    base = path.rsplit("/", 1)[-1].lower()
    return ext_of(path) in CODE_EXT or base in CODE_NAMES or base == "setup.py"


def is_doc_file(path):
    return ext_of(path) in DOC_EXT


def is_minified_or_vendor(path):
    p = path.lower()
    return (".min." in p or "/dist/" in "/" + p or "/vendor/" in "/" + p or "/build/" in "/" + p
            or "/node_modules/" in "/" + p or p.endswith(".map") or "-bundle." in p or ".bundle." in p)


class Report:
    def __init__(self):
        self.findings = {}          # (file, rule) -> finding
        self.meta = {}
        self.meta_notes = []
        self.install_files = []     # 설치·빌드 시 실행될 수 있는 파일 (직접 읽어볼 것)
        self.binaries = []
        self.deps = []
        self.dep_vulns = []
        self.stats = {"files": 0, "bytes": 0, "scanned_text": 0, "skipped_large": 0}
        self.errors = []

    def add(self, sev, rule, cat, title, file="", line=0, snippet="", detail="", raw=None, ctx=""):
        """sev: 맥락을 반영한 최종 심각도, raw: 패턴 자체의 원래 심각도, ctx: 낮춘 이유"""
        raw = raw or sev
        key = (file, rule)
        f = self.findings.get(key)
        if f is None:
            f = {"severity": sev, "raw_severity": raw, "rule": rule, "category": cat, "title": title,
                 "file": file, "hits": [], "count": 0, "detail": detail, "context": ctx}
            self.findings[key] = f
        else:
            if SEV_ORDER.index(sev) > SEV_ORDER.index(f["severity"]):
                f["severity"] = sev
                f["context"] = ctx
                if line or snippet:      # 가장 심각한 근거를 맨 앞에 표시
                    f["hits"].insert(0, {"line": line, "snippet": snippet, "context": ctx})
                    del f["hits"][3:]
                    f["count"] += 1
                    return
            elif sev == f["severity"] and not ctx:
                f["context"] = ""
            if SEV_ORDER.index(raw) > SEV_ORDER.index(f["raw_severity"]):
                f["raw_severity"] = raw
        f["count"] += 1
        if len(f["hits"]) < 3 and (line or snippet):
            f["hits"].append({"line": line, "snippet": snippet, "context": ctx})

    def sorted_findings(self):
        return sorted(self.findings.values(),
                      key=lambda f: (-SEV_ORDER.index(f["severity"]), f["rule"], f["file"]))

    def assess(self):
        """설치 판단: 위험도(0~100), 등급, 판단 근거, 설치 전 할 일"""
        if hasattr(self, "_assess"):
            return self._assess
        reasons, todo = [], []
        # 1) 코드 위험: 규칙마다 가장 심한 것 한 번만 반영 (같은 패턴이 여러 파일에 있어도 중복 가산 안 함)
        best = {}
        for f in self.findings.values():
            if f["rule"].startswith("META_"):
                continue
            pts = RISK_POINTS[f["severity"]]
            if pts > best.get(f["rule"], (0, None))[0]:
                best[f["rule"]] = (pts, f)
        code_pts = sum(p for p, _ in best.values())
        n_files = {}
        for f in self.findings.values():
            n_files[f["rule"]] = n_files.get(f["rule"], 0) + 1
        for pts, f in sorted(best.values(), key=lambda x: -x[0]):
            if pts >= 1:
                more = " 외 %d개 파일" % (n_files[f["rule"]] - 1) if n_files[f["rule"]] > 1 else ""
                reasons.append(("+%g" % pts, "%s — %s%s" % (f["title"], f["file"], more)))
        lowered = [f for f in self.findings.values() if f.get("context") and
                   SEV_ORDER.index(f["raw_severity"]) >= SEV_ORDER.index("MEDIUM")]
        if lowered:
            cnt = {}
            for f in lowered:
                cnt[f["context"]] = cnt.get(f["context"], 0) + 1
            kinds = sorted(cnt, key=lambda k: -cnt[k])
            reasons.append(("↓", "%d건은 실제 실행 코드가 아니라고 판단해 위험도를 낮춤 (%s%s)" % (
                len(lowered), ", ".join(kinds[:3]), " 등" if len(kinds) > 3 else "")))

        # 2) 평판: 오래되고 많이 쓰이는 저장소는 코드 위험을 할인, 신생·포크는 가산
        mult, meta_pts = 1.0, 0
        stars = self.meta.get("스타") or 0
        age = days_since(self.meta.get("생성일"))
        if self.meta and not self.meta.get("포크 여부") and age is not None:
            if stars >= 10000 and age >= 365:
                mult = 0.5
            elif stars >= 1000 and age >= 180:
                mult = 0.7
        if mult < 1:
            reasons.append(("×%g" % mult, "평판이 높은 저장소 (스타 {:,}, 생성 {}일) — 코드 위험 할인".format(stars, age)))
        for f in self.findings.values():
            p = META_POINTS.get(f["rule"], 0)
            if p:
                meta_pts += p
                reasons.append(("+%d" % p, f["title"]))
        if not self.meta:
            reasons.append(("?", "GitHub 평판 정보 없음 (로컬 소스 또는 --offline)"))

        risk = int(min(100, round(code_pts * mult + meta_pts)))
        crit = [f for f in self.findings.values() if f["severity"] == "CRITICAL"]
        if crit:
            risk = max(risk, 85)
        if crit or risk >= 60:
            g = ("설치 금지", "danger", 2, "악성코드에서 쓰는 수법이 발견되었습니다. 설치하지 마세요.")
        elif risk >= 35:
            g = ("격리 환경에서만", "warn", 1,
                 "내 PC에 바로 설치하지 말고 Windows Sandbox·가상머신에서 먼저 실행해 보세요.")
        elif risk >= 15:
            g = ("조건부 설치 가능", "check", 1, "아래 '설치 전 할 일'만 확인하면 설치해도 되는 수준입니다.")
        else:
            g = ("설치 가능", "ok", 0, "알려진 위험 신호가 거의 없습니다.")

        # 3) 설치 전 할 일 (비전문가도 따라 할 수 있는 말로)
        rules = {f["rule"] for f in self.findings.values()}
        if crit:
            todo.append("설치하지 마세요. 이미 설치했다면 백신 정밀검사 후 브라우저·계정 비밀번호를 변경하세요.")
        if "NPM_LIFECYCLE" in rules:
            todo.append("npm 은 'npm install --ignore-scripts' 로 설치하세요 (설치 중 자동 실행 차단).")
        for f in self.findings.values():
            if f["rule"] in ("PY_SETUP_EXEC", "VSCODE_AUTORUN") and f["severity"] in ("HIGH", "CRITICAL"):
                todo.append("'%s' 파일을 열어 표시된 줄이 무엇을 하는지 확인하세요 (모르면 설치 보류)." % f["file"])
        covered = {"PY_SETUP_EXEC", "VSCODE_AUTORUN", "PREBUILT_EXE", "DANGER_EXT"}
        highs = {}
        for f in self.sorted_findings():
            if f["severity"] == "HIGH" and f["rule"] not in covered and not f["rule"].startswith("META_"):
                highs.setdefault(f["rule"], f)
        for f in list(highs.values())[:4]:
            hit = f["hits"][0] if f["hits"] else {}
            todo.append("확인: %s — '%s'%s. 이 기능을 쓰지 않으면 영향 없고, 쓸 거라면 해당 줄이 어디에 접속해 무엇을 "
                        "실행하는지 보세요." % (f["title"], f["file"], (" %d번째 줄" % hit["line"]) if hit.get("line") else ""))
        risky_bins = [b for b in self.binaries if b.get("sha256")]
        if risky_bins:
            todo.append("미리 빌드된 실행파일 %d개: 해당 기능을 쓰지 않으면 무시해도 됩니다. 실행해야 한다면 "
                        "보고서의 VirusTotal 링크로 검사 결과를 확인하세요." % len(risky_bins))
        if "DEP_VULN" in rules or "DEP_MAL_VERSION" in rules:
            todo.append("의존성 패키지는 최신 버전으로 설치하세요 (알려진 취약점 회피).")
        if g[1] in ("warn",):
            todo.append("Windows Sandbox(윈도우 기능 켜기) 또는 가상머신에서 먼저 실행해 보세요.")
        if g[1] != "danger" and self.meta.get("커밋 SHA"):
            todo.append("점검한 커밋(%s)으로 고정해서 설치하세요 (아래 명령어 참고)." % self.meta["커밋 SHA"][:12])
        if g[1] == "danger":
            todo = ["설치하지 마세요. 이미 설치했다면 백신 정밀검사 후 브라우저·계정 비밀번호를 변경하세요.",
                    "판단 근거에 나온 파일을 GitHub 에 신고(Report repository)하는 것도 도움이 됩니다."]
        if not todo:
            todo.append("특별히 할 일 없음.")
        self._assess = {"label": g[0], "cls": g[1], "code": g[2], "summary": g[3], "risk": risk,
                        "reasons": reasons[:10], "todo": todo}
        return self._assess

    def verdict(self):
        a = self.assess()
        return a["label"], a["cls"], a["risk"], a["code"]


# ─────────────────────────────── 네트워크 ───────────────────────────────
def http_get(url, accept="application/json", timeout=60, data=None, max_bytes=None):
    headers = {"User-Agent": UA, "Accept": accept}
    tok = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    if tok and "api.github.com" in url:
        headers["Authorization"] = "Bearer " + tok
    if data is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(data).encode()
    req = urllib.request.Request(url, headers=headers, data=data)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        if max_bytes is None:
            return r.read()
        buf = io.BytesIO()
        while True:
            chunk = r.read(1024 * 256)
            if not chunk:
                break
            buf.write(chunk)
            if buf.tell() > max_bytes:
                raise RuntimeError("다운로드 크기 제한(%d MB) 초과" % (max_bytes // 1024 // 1024))
            sys.stderr.write("\r  내려받는 중... %.1f MB" % (buf.tell() / 1024 / 1024))
        sys.stderr.write("\n")
        return buf.getvalue()


def gh_json(path):
    return json.loads(http_get("https://api.github.com" + path).decode("utf-8"))


def parse_github_target(t):
    t = t.strip()
    m = re.match(r"^(?:https?://)?(?:www\.)?github\.com/([\w.-]+)/([\w.-]+?)(?:\.git)?(?:/(?:tree|commit|releases/tag)/([^\s?#]+))?/?(?:[?#].*)?$", t)
    if m:
        return m.group(1), m.group(2), m.group(3)
    m = re.match(r"^([\w.-]+)/([\w.-]+)$", t)
    if m and not os.path.exists(t):
        return m.group(1), m.group(2), None
    return None


def days_since(iso):
    if not iso:
        return None
    d = dt.datetime.strptime(iso[:19], "%Y-%m-%dT%H:%M:%S")
    return (dt.datetime.utcnow() - d).days


def check_metadata(rep, owner, repo, ref):
    """GitHub 저장소/계정 평판 확인. 반환: 점검할 커밋 SHA"""
    info = gh_json("/repos/%s/%s" % (owner, repo))
    ref = ref or info.get("default_branch")
    commit = gh_json("/repos/%s/%s/commits/%s" % (owner, repo, urllib.request.quote(ref, safe="")))
    sha = commit["sha"]
    user = {}
    try:
        user = gh_json("/users/%s" % owner)
    except Exception as e:  # noqa
        rep.errors.append("소유자 정보 조회 실패: %s" % e)

    m = rep.meta
    m.update({
        "저장소": info.get("full_name"), "URL": info.get("html_url"), "설명": info.get("description") or "",
        "점검 기준(ref)": ref, "커밋 SHA": sha,
        "커밋 날짜": commit.get("commit", {}).get("committer", {}).get("date"),
        "스타": info.get("stargazers_count"), "포크 수": info.get("forks_count"),
        "열린 이슈": info.get("open_issues_count"),
        "라이선스": (info.get("license") or {}).get("spdx_id") or "없음",
        "생성일": info.get("created_at"), "최근 푸시": info.get("pushed_at"),
        "보관(archived)": info.get("archived"), "포크 여부": info.get("fork"),
        "소유자 유형": user.get("type"), "소유자 가입일": user.get("created_at"),
        "소유자 공개 저장소 수": user.get("public_repos"), "소유자 팔로워": user.get("followers"),
    })
    if info.get("fork") and info.get("parent"):
        m["원본 저장소"] = info["parent"].get("full_name")

    def note(sev, rule, title, detail=""):
        rep.add(sev, rule, "평판", title, file="(저장소 정보)", detail=detail)

    age = days_since(info.get("created_at"))
    stars = info.get("stargazers_count") or 0
    if age is not None and age < 30:
        note("MEDIUM", "META_NEW_REPO", "생성된 지 %d일 된 신생 저장소" % age,
             "악성 저장소는 대부분 만들어진 지 얼마 안 된 상태로 유포됩니다.")
    uage = days_since(user.get("created_at"))
    if uage is not None and uage < 90:
        note("MEDIUM", "META_NEW_OWNER", "소유자 계정이 가입한 지 %d일밖에 안 됨" % uage,
             "새로 만든 계정으로 악성 저장소를 올리는 경우가 많습니다.")
    if stars < 5:
        note("LOW", "META_LOW_STARS", "스타 %d개 - 검증한 사용자가 거의 없음" % stars)
    if age is not None and age < 60 and stars > 500:
        note("LOW", "META_STAR_SPIKE", "%d일 만에 스타 %d개 - 스타 조작 가능성" % (age, stars),
             "단기간에 스타가 급증한 저장소는 구매한 스타로 신뢰를 위장하는 경우가 있습니다.")
    if info.get("fork") and info.get("parent"):
        p = info["parent"]
        note("MEDIUM", "META_FORK", "원본(%s)을 복제한 포크 저장소" % p.get("full_name"),
             "원본 대신 포크를 설치하려는 이유가 없다면 원본(스타 %s개)을 사용하세요. "
             "인기 프로젝트를 포크해 악성코드를 끼워 넣는 수법이 흔합니다." % p.get("stargazers_count"))
    if info.get("archived"):
        note("LOW", "META_ARCHIVED", "보관(archived)된 저장소 - 더 이상 보안 패치가 없음")
    if not info.get("license"):
        note("LOW", "META_NO_LICENSE", "라이선스 표기 없음")
    pushed = days_since(info.get("pushed_at"))
    if pushed is not None and pushed > 730:
        note("LOW", "META_STALE", "%d일(약 %d년) 동안 업데이트 없음" % (pushed, pushed // 365))
    return sha


def osv_query(rep, deps):
    """OSV.dev 에 의존성 취약점/악성 패키지 조회 (패키지 이름·버전만 전송)"""
    if not deps:
        return
    queries = []
    for d in deps:
        q = {"package": {"name": d["name"], "ecosystem": d["eco"]}}
        if d.get("version"):
            q["version"] = d["version"]
        queries.append(q)
    for i in range(0, len(queries), 1000):
        chunk = queries[i:i + 1000]
        res = json.loads(http_get("https://api.osv.dev/v1/querybatch", data={"queries": chunk}).decode())
        for d, r in zip(deps[i:i + 1000], res.get("results", [])):
            ids = [v["id"] for v in r.get("vulns", [])]
            mal = [x for x in ids if x.startswith("MAL-")]
            if not d.get("version"):
                ids = mal           # 버전 미상이면 '악성 패키지' 여부만 판단
                whole, partial = [], []
                for x in mal:
                    (whole if mal_whole_package(x) else partial).append(x)
                if partial:
                    rep.add("MEDIUM", "DEP_MAL_VERSION", "의존성",
                            "과거 특정 버전이 악성으로 오염된 이력이 있는 패키지: %s (%s)" % (d["name"], d["eco"]),
                            file=d["file"], snippet=", ".join(partial[:5]),
                            detail="공급망 공격으로 일부 버전이 악성으로 배포됐던 패키지입니다. 버전 범위(%s)가 "
                                   "해당 버전을 포함하지 않는지, lock 파일로 버전을 고정했는지 확인하세요."
                                   % (d.get("spec") or "미지정"))
                mal = whole
            if mal:
                rep.add("CRITICAL", "DEP_MALICIOUS", "의존성",
                        "알려진 악성 패키지 의존: %s (%s)" % (d["name"], d["eco"]), file=d["file"],
                        snippet=", ".join(mal[:5]),
                        detail="OSV 악성 패키지 DB 에 등록된 패키지입니다. 절대 설치하지 마세요.")
            if ids:
                rep.dep_vulns.append({"name": d["name"], "version": d.get("version") or "?",
                                      "eco": d["eco"], "file": d["file"], "ids": ids})
    vuln_only = [v for v in rep.dep_vulns if not all(x.startswith("MAL-") for x in v["ids"])]
    if vuln_only:
        rep.add("MEDIUM", "DEP_VULN", "의존성",
                "알려진 취약점이 있는 의존성 %d개 (아래 '의존성 취약점' 참고)" % len(vuln_only),
                file="(의존성)",
                detail="악성은 아니지만 보안 패치된 버전으로 올려서 설치하는 것이 좋습니다.")


_MAL_CACHE = {}


def mal_whole_package(vid):
    """MAL 항목이 패키지 전체(모든 버전)를 악성으로 보는지 여부"""
    if vid not in _MAL_CACHE:
        try:
            v = json.loads(http_get("https://api.osv.dev/v1/vulns/" + vid).decode())
            whole = False
            for a in v.get("affected", []):
                for r in a.get("ranges", []):
                    ev = r.get("events", [])
                    if any(e.get("introduced") == "0" for e in ev) and \
                            not any("fixed" in e or "last_affected" in e for e in ev):
                        whole = True
                if not a.get("ranges") and not a.get("versions"):
                    whole = True
            _MAL_CACHE[vid] = whole
        except Exception:
            _MAL_CACHE[vid] = True      # 확인 불가 시 보수적으로 판단
    return _MAL_CACHE[vid]


def vt_lookup(rep):
    key = os.environ.get("VT_API_KEY")
    if not key:
        return
    for b in rep.binaries[:20]:          # 무료 API 한도 고려
        if not b.get("sha256"):
            continue
        req = urllib.request.Request("https://www.virustotal.com/api/v3/files/" + b["sha256"],
                                     headers={"x-apikey": key, "User-Agent": UA})
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                st = json.loads(r.read())["data"]["attributes"]["last_analysis_stats"]
            b["virustotal"] = "악성 %d / 의심 %d / 정상 %d" % (st.get("malicious", 0), st.get("suspicious", 0),
                                                         st.get("harmless", 0) + st.get("undetected", 0))
            if st.get("malicious", 0) >= 3:
                rep.add("CRITICAL", "VT_MALICIOUS", "바이너리", "VirusTotal 에서 악성으로 탐지된 파일",
                        file=b["file"], snippet=b["virustotal"])
        except urllib.error.HTTPError as e:
            b["virustotal"] = "VirusTotal 미등록" if e.code == 404 else "조회 실패(%d)" % e.code
        except Exception as e:  # noqa
            b["virustotal"] = "조회 실패: %s" % e
        time.sleep(15)                   # 무료 키: 분당 4회


# ─────────────────────────────── 패턴 규칙 ───────────────────────────────
# (규칙ID, 심각도, 분류, 설명, 정규식)
RULES = [
    ("PIPE_SHELL", "HIGH", "원격실행", "인터넷에서 받은 스크립트를 바로 셸로 실행 (curl | sh)",
     r"\b(curl|wget)\b[^\n|;]{0,300}\|\s*(sudo\s+)?(ba|z|da)?sh\b"),
    ("PS_DOWNLOAD_EXEC", "HIGH", "원격실행", "PowerShell 로 원격 스크립트를 받아 바로 실행 (IEX)",
     r"(?i)\b(iex|invoke-expression)\b[^\n]{0,200}(downloadstring|invoke-webrequest|\biwr\b|\birm\b|invoke-restmethod|net\.webclient)"
     r"|(downloadstring|invoke-webrequest|\biwr\b|\birm\b|invoke-restmethod)[^\n]{0,200}\|\s*(iex|invoke-expression)\b"),
    ("PS_ENCODED", "HIGH", "난독화", "PowerShell 인코딩 명령 실행 (-EncodedCommand)",
     r"(?i)powershell(\.exe)?[^\n]{0,120}\s-(e|ec|enc|encodedcommand)\s+[A-Za-z0-9+/=]{20,}"),
    ("PS_HIDDEN", "MEDIUM", "은닉", "창을 숨기고 PowerShell 실행",
     r"(?i)powershell[^\n]{0,100}-w(in|indowstyle)?\s+hidden"),
    ("LOLBIN", "HIGH", "원격실행", "윈도우 기본 도구를 악용한 다운로드/실행 (certutil·bitsadmin·mshta·regsvr32)",
     r"(?i)certutil(\.exe)?\s[^\n]{0,60}-(urlcache|decode)\b|bitsadmin(\.exe)?\s+/transfer|mshta(\.exe)?\s+[\"']?(https?:|vbscript:|javascript:)"
     r"|regsvr32[^\n]{0,80}/i:\s*https?:|rundll32[^\n]{0,80}javascript:"),
    ("DEFENDER_OFF", "CRITICAL", "보안우회", "백신(Windows Defender) 무력화 또는 검사 예외 등록",
     r"(?i)(set|add)-mppreference\b[^\n]{0,120}(exclusion|disable)|disableantispyware|disablerealtimemonitoring"),
    ("UAC_BYPASS", "HIGH", "권한상승", "UAC 우회 기법 흔적",
     r"(?i)ms-settings\\+shell\\+open\\+command|\bfodhelper(\.exe)?\b|\bcomputerdefaults\.exe\b|mscfile\\+shell\\+open"),
    ("PERSIST_RUNKEY", "HIGH", "지속성", "윈도우 시작 시 자동 실행 등록 (Run 레지스트리)",
     r"(?i)\\currentversion\\+run(once)?\b"),
    ("PERSIST_SCHTASK", "MEDIUM", "지속성", "예약 작업 등록 (schtasks)", r"(?i)schtasks(\.exe)?\s+/create"),
    ("PERSIST_STARTUP", "MEDIUM", "지속성", "시작프로그램 폴더 사용",
     r"(?i)start menu\\+programs\\+startup|shell:startup|\\startup\\[^\n]{0,40}\.(lnk|exe|bat|vbs)"),
    ("PERSIST_UNIX", "MEDIUM", "지속성", "crontab / LaunchAgent / 셸 시작파일 변조",
     r"\bcrontab\s+-[a-z]*\s|LaunchAgents/[^\s\"']+\.plist|>>\s*~?/?[\w/.]*\.(bashrc|zshrc|profile|bash_profile)\b"),
    ("REMOTE_EXEC", "CRITICAL", "원격실행", "네트워크에서 받은 코드를 exec/eval 로 실행",
     r"\b(exec|eval)\s*\([^\n]{0,150}(requests\.(get|post)|urlopen|urllib\.request|\bfetch\(|https?\.get\(|axios\.get|\.text\(\)|\.content\b)"),
    ("PY_OBF_EXEC", "HIGH", "난독화", "디코딩한 코드를 바로 실행 (exec/eval + base64·zlib·marshal)",
     r"\b(exec|eval)\s*\(\s*(compile\s*\()?\s*[\w.]*\(?\s*[\w.]*(b64decode|b32decode|b85decode|a85decode|decompress|unhexlify|fromhex|marshal\.loads|codecs\.decode|bytes\.fromhex)\s*\("),
    ("PY_MARSHAL", "HIGH", "난독화", "marshal 로 숨겨진 바이트코드 로드", r"\bmarshal\.loads\s*\("),
    ("PY_IMPORT_OBF", "MEDIUM", "난독화", "__import__ 로 모듈 이름을 숨겨서 로드",
     r"__import__\s*\(\s*(['\"](base64|zlib|marshal|subprocess|socket|ctypes)['\"]|[\w.]*(decode|join|chr)\s*\()"),
    ("JS_OBF_EVAL", "HIGH", "난독화", "디코딩한 문자열을 eval/Function 으로 실행",
     r"\b(eval|Function)\s*\(\s*(atob|Buffer\.from|unescape|decodeURIComponent|String\.fromCharCode)\s*\("),
    ("JS_CHARCODE", "MEDIUM", "난독화", "String.fromCharCode 로 문자열 대량 조립",
     r"fromCharCode\s*\(\s*(\d+\s*,\s*){20,}"),
    ("JS_CHILD_NET", "MEDIUM", "원격실행", "child_process 로 다운로드 명령 실행",
     r"(exec|execSync|spawn)\s*\(\s*[`'\"][^\n]{0,40}(curl|wget|powershell|certutil|bitsadmin)"),
    ("EXFIL_ENDPOINT", "HIGH", "유출", "데이터 유출에 자주 쓰이는 주소 (Discord 웹훅·Telegram 봇·페이스트/터널 서비스)",
     r"(?i)discord(app)?\.com/api/webhooks/|api\.telegram\.org/bot|pastebin\.com/raw|paste\.ee/r/|hastebin\.com/raw"
     r"|transfer\.sh/|webhook\.site/|requestbin|pipedream\.net|ngrok(-free)?\.(io|app)|\binteract\.sh\b|\boast\.(fun|me|pro|live|site|online)\b|burpcollaborator\.net"),
    ("CRED_BROWSER", "HIGH", "자격증명탈취", "브라우저 저장 비밀번호·쿠키 파일 접근",
     r"(?i)[\\/]login data\b|[\\/]local state\b|\bcookies\.sqlite\b|\blogins\.json\b|\bkey4\.db\b|['\"]os_crypt['\"]|encrypted_key"),
    ("CRED_DISCORD", "HIGH", "자격증명탈취", "Discord 토큰 저장소 접근",
     r"(?i)discord[^\n]{0,80}local storage[\\/]+leveldb|dQw4w9WgXcQ:"),
    ("CRED_WALLET", "HIGH", "자격증명탈취", "암호화폐 지갑 데이터 접근",
     r"(?i)nkbihfbeogaeaoehlefnkodbefgpgknn|ejbalbakoplchlghecdalmeeeajnimhm|bfnaelmomeimhlpmgjnjophhpkkoljpa|hnfanknocfeofbddgcijnmhnfnkdnaad"
     r"|\bwallet\.dat\b|exodus[\\/]+exodus\.wallet|electrum[\\/]+wallets"),
    ("CRED_FILES", "MEDIUM", "자격증명탈취", "SSH 키·클라우드·Git 자격증명 파일 접근",
     r"\.ssh[\\/]+id_(rsa|ed25519|ecdsa|dsa)\b|\.aws[\\/]+credentials|\.docker[\\/]+config\.json|\.kube[\\/]+config\b|\.git-credentials|\.config[\\/]+gcloud"),
    ("REVERSE_SHELL", "CRITICAL", "원격제어", "리버스 셸(공격자에게 원격 접속 제공) 패턴",
     r"/dev/tcp/\d|\bnc(at)?\b[^\n]{0,40}\s-[ce]\s+/bin/(ba)?sh|os\.dup2\s*\(\s*\w+\.fileno\(\)\s*,\s*[012]\s*\)|pty\.spawn\s*\(\s*['\"]/bin/(ba)?sh"),
    ("PROC_INJECT", "HIGH", "원격제어", "다른 프로세스 메모리에 코드 주입하는 API",
     r"\b(VirtualAllocEx|WriteProcessMemory|CreateRemoteThread|NtUnmapViewOfSection|QueueUserAPC|NtWriteVirtualMemory)\b"),
    ("KEYLOGGER", "MEDIUM", "자격증명탈취", "키보드 입력 가로채기",
     r"SetWindowsHookEx[AW]?\s*\(\s*(WH_KEYBOARD_LL|13)\b|\bpynput\.keyboard\b|GetAsyncKeyState"),
    ("ANTI_ANALYSIS", "MEDIUM", "은닉", "디버거·가상머신·분석도구 탐지 (분석 회피)",
     r"\b(IsDebuggerPresent|CheckRemoteDebuggerPresent)\b|(?i:sbiedll\.dll|vboxservice\.exe|vmtoolsd\.exe|wireshark\.exe|procmon\.exe|x64dbg|ollydbg)"),
    ("MINER", "HIGH", "채굴", "암호화폐 채굴 관련 문자열", r"(?i)stratum\+(tcp|ssl)://|\bxmrig\b|\bcoinhive\b|\bnicehash\b"),
    ("RAW_IP_URL", "MEDIUM", "네트워크", "도메인 없이 IP 주소로 직접 접속하는 URL",
     r"https?://(?!127\.|0\.0\.0\.0|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|169\.254\.|255\.)(\d{1,3}\.){3}\d{1,3}\b"),
    ("SHORT_URL", "LOW", "네트워크", "단축 URL 사용 (실제 주소 은닉)",
     r"https?://(bit\.ly|tinyurl\.com|is\.gd|t\.co|goo\.gl|cutt\.ly|rb\.gy|shorturl\.at)/"),
]
RULES_C = [(r[0], r[1], r[2], r[3], re.compile(r[4])) for r in RULES]

NET_SEND_RE = re.compile(r"(?i)requests\.post|urllib\.request|urlopen|http\.client|\bfetch\(|axios\.|XMLHttpRequest|https?\.request"
                         r"|net\.webclient|invoke-webrequest|invoke-restmethod|\bcurl\b|\bwget\b|smtplib|socket\.connect")
BIDI_RE = re.compile("[\u202a-\u202e\u2066-\u2069]")
ZW_RE = re.compile("[\u200b\u200c\u200d\u2060]")
HIDDEN_PAD_RE = re.compile(r"[^\s][ \t]{180,}[^\s]")
B64_BLOB_RE = re.compile(r"[A-Za-z0-9+/]{3000,}={0,2}")
OBF_0X_RE = re.compile(r"\b_0x[a-f0-9]{4,6}\b")

EXEC_EXT = {".exe", ".dll", ".sys", ".scr", ".com", ".pif", ".cpl", ".ocx", ".so", ".dylib", ".bin", ".elf", ".node"}
NATIVE_OK_EXT = {".o", ".obj", ".a", ".lib", ".ko", ".efi", ".drv", ".mui", ".tlb", ".exp", ".out", ".axf",
                 ".dbg", ".debug", ".pdb", ".prx", ".mex", ".mexw64", ".mexa64", ".mexmaci64"}
DANGER_EXT = {".lnk", ".scr", ".hta", ".vbe", ".jse", ".wsf", ".wsh", ".pif", ".cpl", ".url", ".iso", ".img", ".vhd", ".chm"}
PKG_EXT = {".jar", ".war", ".pyc", ".pyd", ".whl", ".egg", ".nupkg", ".apk", ".msi", ".msix", ".appx", ".dmg",
           ".pkg", ".deb", ".rpm", ".crx", ".xpi", ".vsix"}
ARCH_EXT = {".zip", ".7z", ".rar", ".tar", ".tar.gz", ".tgz", ".gz", ".bz2", ".xz", ".cab"}
INSTALL_NAMES = {"setup.py", "setup.cfg", "pyproject.toml", "package.json", "makefile", "install.sh", "install.ps1",
                 "install.bat", "install.cmd", "setup.sh", "setup.bat", "setup.ps1", "bootstrap.sh", "build.rs",
                 "binding.gyp", "cmakelists.txt", "configure", "build.gradle", "pom.xml", "gemfile", "rakefile",
                 "dockerfile", "docker-compose.yml", "requirements.txt", "build.sh", "build.bat", "run.bat", "start.bat"}


def magic_kind(head, ext):
    if head[:2] == b"MZ":
        return "Windows 실행파일(PE)"
    if head[:4] == b"\x7fELF":
        return "Linux 실행파일(ELF)"
    if head[:4] in (b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe", b"\xcf\xfa\xed\xfe"):
        return "macOS 실행파일(Mach-O)"
    if head[:4] == b"\xca\xfe\xba\xbe" and ext != ".class":
        return "macOS 유니버설 실행파일"
    return None


# ─────────────────────────────── 파일 검사 ───────────────────────────────
def snippet_at(text, start, end):
    ls = text.rfind("\n", 0, start) + 1
    le = text.find("\n", end)
    le = len(text) if le < 0 else le
    line = text[ls:le]
    if len(line) > 200:
        rel = start - ls
        a = max(0, rel - 80)
        line = ("…" if a else "") + line[a:a + 200] + "…"
    return line.strip()


# 문자열·주석 안에 있어도 그 자체가 위험 신호인 규칙 (맥락으로 낮추지 않음)
STRICT_RULES = {"EXFIL_ENDPOINT", "CRED_BROWSER", "CRED_DISCORD", "CRED_WALLET", "DEFENDER_OFF", "REVERSE_SHELL",
                "MINER", "REMOTE_EXEC", "PY_OBF_EXEC", "PY_MARSHAL", "JS_OBF_EVAL", "PS_ENCODED"}
DISPLAY_RE = re.compile(r"(?i)\b(print|echo|click\.(echo|secho)|console\.(log|error|warn|info)|log(ger|ging)?\.(info|warn|warning|error|debug|exception)"
                        r"|write-host|write-output|help\s*=|description\s*=|usage|hint|message|msg|raise\s+\w+|errors?\s*[=:(]"
                        r"|install(ation)?\s*:|to install|please install|run:|manually|instructions?)")
EXEC_CALL_RE = re.compile(r"(?i)subprocess|os\.system|os\.popen|popen|\bexec(sync|file)?\s*\(|spawn\s*\(|shell\s*=\s*true"
                          r"|start-process|child_process|\brun\s*\(\s*\[|\bcall\s*\(\s*\[")
TEST_PATH_RE = re.compile(r"(?i)(^|/)(tests?|__tests__|spec|examples?|samples?|docs?|fixtures?|benchmarks?)/"
                          r"|(^|/)test_[^/]*$|_test\.\w+$|\.(test|spec)\.\w+$")
CMD_VALUE_RE = re.compile(r"(?i)[\"']?\b(install_?cmd|install_?command|cmd|command|commands|script|run|exec|post_?install|pre_?install)[\"']?\s*[:=]\s*[\"'`]?[^\"'`]*$")
COMMENT_PREFIX = ("#", "//", "/*", "*", "<!--", "rem ", "REM ", "::", '"""', "'''", "--")


def context_of(rule, path, text, pos):
    """패턴이 실제로 실행되는 코드인지, 안내 문구/주석/테스트인지 판단.
    반환: (이유, 심각도를 낮출 단계 수)"""
    if rule in STRICT_RULES:
        return "", 0
    ls = text.rfind("\n", 0, pos) + 1
    le = text.find("\n", pos)
    line = text[ls:le if le >= 0 else len(text)]
    pre = line[:pos - ls]
    if line.lstrip().startswith(COMMENT_PREFIX) and not path.lower().endswith((".md", ".css")):
        return "주석", 2
    runs = EXEC_CALL_RE.search(line)
    if CMD_VALUE_RE.search(pre):   # 프로그램이 나중에 실행할 '명령' 값 (설치 명령 목록 등) → 낮추지 않음
        return ("테스트·예제·문서 폴더의 코드", 1) if TEST_PATH_RE.search(path) else ("", 0)
    if not runs and DISPLAY_RE.search(line):
        return "화면에 보여주는 안내 문구", 2
    if ext_of(path) in (".py", ".pyw") and (text.count('"""', 0, pos) % 2 == 1 or text.count("'''", 0, pos) % 2 == 1):
        return "설명문(docstring) 또는 여러 줄 문자열", 1
    in_str = (pre.count('"') - pre.count('\\"')) % 2 == 1 or (pre.count("'") - pre.count("\\'")) % 2 == 1
    if in_str and not runs and ext_of(path) not in (".sh", ".bash", ".zsh", ".bat", ".cmd", ".ps1", ".psm1"):
        return "실행되지 않는 문자열", 1
    if TEST_PATH_RE.search(path):
        return "테스트·예제·문서 폴더의 코드", 1
    return "", 0


def scan_text(rep, path, text):
    doc = is_doc_file(path)
    code = is_code_file(path)
    nl = [m.start() for m in re.finditer("\n", text)]

    def lineno(pos):
        return bisect.bisect_left(nl, pos) + 1

    cats = set()
    for rid, sev, cat, title, rx in RULES_C:
        n = 0
        for m in rx.finditer(text):
            if doc:
                ctx, steps = "문서(README 등)의 설명", (1 if rid in STRICT_RULES else 2)
            else:
                ctx, steps = context_of(rid, path, text, m.start())
            s = sev
            for _ in range(steps):
                s = downgrade(s)
            rep.add(s, rid, cat, title, path, lineno(m.start()), snippet_at(text, m.start(), m.end()),
                    raw=sev, ctx=ctx)
            if steps == 0:
                cats.add(cat)       # 실제 코드로 판단된 것만 조합 탐지에 사용
            n += 1
            if n >= 50:
                break

    # 조합 탐지: 자격증명 수집 + 외부 전송
    if not doc and "자격증명탈취" in cats and "유출" in cats:
        rep.add("CRITICAL", "COMBO_STEALER", "자격증명탈취",
                "자격증명 수집 + 유출용 주소(웹훅·봇 등)가 한 파일에 있음 (정보탈취형 악성코드 전형)", path,
                detail="비밀번호/토큰/지갑을 읽는 코드와 Discord 웹훅·Telegram 봇 같은 전송 주소가 같은 파일에 있습니다.")
    elif not doc and "자격증명탈취" in cats and NET_SEND_RE.search(text):
        rep.add("HIGH", "COMBO_CRED_NET", "자격증명탈취",
                "자격증명 파일 접근 + 네트워크 통신 코드가 한 파일에 있음", path,
                detail="쿠키 가져오기 같은 정상 기능일 수도 있지만, 읽은 값이 어디로 전송되는지 반드시 확인하세요.")

    m = BIDI_RE.search(text)
    if m:
        rep.add("HIGH" if code else "LOW", "TROJAN_SOURCE", "은닉",
                "양방향(BiDi) 제어문자 - 화면에 보이는 코드와 실제 실행 코드가 다를 수 있음 (Trojan Source)",
                path, lineno(m.start()), repr(snippet_at(text, m.start(), m.end()))[:200])
    if code:
        m = ZW_RE.search(text)
        if m:
            rep.add("LOW", "ZERO_WIDTH", "은닉", "보이지 않는 문자(Zero-width) 포함", path, lineno(m.start()),
                    repr(snippet_at(text, m.start(), m.end()))[:200])
        m = HIDDEN_PAD_RE.search(text)
        if m and not path.lower().endswith((".json", ".csv", ".svg")):
            rep.add("HIGH", "HIDDEN_PAD", "은닉",
                    "긴 공백 뒤에 코드가 숨어 있음 (에디터 화면 밖으로 밀어낸 코드)", path, lineno(m.start()),
                    snippet_at(text, m.end() - 1, m.end()))
        if not is_minified_or_vendor(path):
            n0x = len(OBF_0X_RE.findall(text[:500000]))
            if n0x >= 30:
                rep.add("HIGH", "JS_OBFUSCATOR", "난독화", "자동 난독화 도구로 변환된 코드 (_0x 변수 %d개)" % n0x, path)
            m = B64_BLOB_RE.search(text)
            if m:
                rep.add("MEDIUM", "B64_BLOB", "난독화",
                        "소스코드 안에 매우 긴 인코딩 문자열 (%d자) - 숨겨진 페이로드 가능성" % (m.end() - m.start()),
                        path, lineno(m.start()), text[m.start():m.start() + 80] + "…")
            longest = max((len(l) for l in text.split("\n")), default=0)
            if longest > 5000 and not m:
                rep.add("MEDIUM", "LONG_LINE", "난독화", "한 줄이 %d자인 코드 (압축·난독화 의심)" % longest, path)


def check_install_hooks(rep, path, text):
    base = path.rsplit("/", 1)[-1].lower()
    low = path.lower()
    depth = path.count("/")

    if base == "package.json" and "/node_modules/" not in "/" + low:
        try:
            pj = json.loads(text)
        except Exception:
            pj = {}
        scripts = pj.get("scripts") or {}
        for k in ("preinstall", "install", "postinstall", "prepare", "prepublish", "preprepare", "postprepare"):
            if k in scripts:
                rep.add("MEDIUM", "NPM_LIFECYCLE", "설치훅", "npm install 시 자동 실행되는 스크립트 (%s)" % k,
                        path, 0, "%s: %s" % (k, str(scripts[k])[:180]),
                        detail="npm install 하는 순간 실행됩니다. 명령 내용을 반드시 확인하세요. "
                               "불안하면 'npm install --ignore-scripts' 로 설치하세요.")
        for sec in ("dependencies", "devDependencies", "optionalDependencies"):
            for name, ver in (pj.get(sec) or {}).items():
                v = str(ver)
                if re.match(r"(git\+|git:|github:|https?:|file:|link:|[\w-]+/[\w.-]+(#|$))", v):
                    rep.add("MEDIUM", "DEP_URL", "의존성", "레지스트리가 아닌 곳(URL/깃/로컬)에서 받는 의존성",
                            path, 0, "%s: %s" % (name, v))

    elif base == "setup.py":
        rep.add("INFO", "PY_SETUP", "설치훅", "pip install 시 setup.py 가 실행됨 (내용 확인 필요)", path)
        m = re.search(r"\b(subprocess\.|os\.system|os\.popen|urlopen|urllib\.request|requests\.|socket\.|exec\(|eval\()", text)
        if re.search(r"\bcmdclass\s*=", text):
            p = text.find("cmdclass")
            if m:
                rep.add("MEDIUM", "PY_CMDCLASS", "설치훅", "설치 명령을 재정의(cmdclass) - 설치 중 임의 코드 실행", path,
                        0, snippet_at(text, p, p + 8))
            else:
                rep.add("LOW", "PY_CMDCLASS", "설치훅",
                        "설치 명령을 재정의(cmdclass) - 외부 명령·네트워크 사용은 없음 (빌드용 흔한 방식)", path,
                        0, snippet_at(text, p, p + 8), raw="MEDIUM", ctx="외부 명령·네트워크 없음")
        if m:
            rep.add("HIGH", "PY_SETUP_EXEC", "설치훅", "setup.py 에서 외부 명령·네트워크·exec 사용", path,
                    text.count("\n", 0, m.start()) + 1, snippet_at(text, m.start(), m.end()),
                    detail="정상 패키지는 setup.py 에서 네트워크 접속이나 외부 명령을 거의 쓰지 않습니다.")

    elif re.match(r"requirements.*\.txt$", base) or base.endswith(".in") and "requirements" in base:
        for i, l in enumerate(text.splitlines(), 1):
            s = l.strip()
            if re.match(r"(-i|--index-url|--extra-index-url|--trusted-host|-f|--find-links)\b", s):
                rep.add("MEDIUM", "PIP_INDEX", "의존성", "비공식 패키지 저장소 지정 (의존성 바꿔치기 위험)", path, i, s)
            elif re.search(r"(git\+|https?://)", s):
                rep.add("MEDIUM", "DEP_URL", "의존성", "PyPI 가 아닌 URL/깃에서 받는 의존성", path, i, s)

    elif base in (".npmrc", ".yarnrc", ".yarnrc.yml", "pip.conf", "pip.ini", ".pypirc"):
        for i, l in enumerate(text.splitlines(), 1):
            if re.search(r"(registry|index-url|index_url|npmRegistryServer)\s*[=:]", l) and \
                    "registry.npmjs.org" not in l and "pypi.org" not in l:
                rep.add("MEDIUM", "REGISTRY_OVERRIDE", "의존성", "패키지 저장소를 다른 곳으로 변경", path, i, l.strip())

    elif low.endswith(".vscode/tasks.json"):
        if re.search(r"\"runOn\"\s*:\s*\"folderOpen\"", text):
            rep.add("HIGH", "VSCODE_AUTORUN", "설치훅",
                    "VS Code 로 폴더를 열기만 해도 명령이 자동 실행됨 (runOn: folderOpen)", path, 0,
                    snippet_at(text, text.find("runOn"), text.find("runOn") + 5),
                    detail="가짜 채용과제·오픈소스로 위장한 공격에서 자주 쓰입니다. "
                           "VS Code '제한 모드'에서 열고, 이 파일 내용을 먼저 확인하세요.")
    elif low.endswith(".vscode/settings.json") and re.search(r"(?i)\"[\w.]*(path|executable|command)\"\s*:", text):
        rep.add("LOW", "VSCODE_SETTINGS", "설치훅", "VS Code 작업공간 설정에서 실행 경로 지정", path)

    elif base == ".gitattributes" and re.search(r"\bfilter=", text):
        rep.add("LOW", "GIT_FILTER", "설치훅", "git filter 지정 (clone 환경에 따라 명령 실행 가능)", path)
    elif base == ".gitmodules":
        urls = re.findall(r"url\s*=\s*(\S+)", text)
        rep.add("INFO", "SUBMODULE", "기타", "서브모듈 %d개 - 이 점검에는 포함되지 않음 (별도 점검 필요)" % len(urls),
                path, 0, ", ".join(urls[:5]))

    if base in INSTALL_NAMES and depth <= 1:
        rep.install_files.append(path)


# ─────────────────────────────── 의존성 수집 ───────────────────────────────
PYPI_POPULAR = """requests numpy pandas django flask urllib3 setuptools boto3 botocore six python-dateutil pyyaml certifi
idna charset-normalizer cryptography pillow matplotlib scipy scikit-learn tensorflow torch beautifulsoup4 selenium
pytest jinja2 click colorama sqlalchemy pydantic fastapi uvicorn openai anthropic transformers aiohttp httpx lxml
psutil paramiko pymysql psycopg2 redis tqdm opencv-python discord.py web3 pycryptodome pyinstaller keras""".split()
NPM_POPULAR = """react react-dom lodash express axios chalk commander moment vue jquery webpack typescript eslint prettier
next dotenv uuid debug request yargs async bluebird underscore cross-env nodemon socket.io mongoose body-parser cors
jsonwebtoken bcrypt ethers web3 discord.js electron puppeteer colors node-fetch ws""".split()


def lev1(a, b):
    """편집거리가 정확히 1인지 (오타 위장 패키지 탐지)"""
    if a == b or abs(len(a) - len(b)) > 1:
        return False
    if len(a) == len(b):
        d = [i for i in range(len(a)) if a[i] != b[i]]
        return len(d) == 1 or (len(d) == 2 and d[1] == d[0] + 1 and a[d[0]] == b[d[1]] and a[d[1]] == b[d[0]])
    s, l = (a, b) if len(a) < len(b) else (b, a)
    for i in range(len(l)):
        if l[:i] + l[i + 1:] == s:
            return True
    return False


def norm_py(n):
    return re.sub(r"[-_.]+", "-", n).lower()


def collect_deps(rep, path, text):
    base = path.rsplit("/", 1)[-1].lower()
    if "/node_modules/" in "/" + path.lower():
        return
    out = []
    if re.match(r"requirements.*\.txt$", base):
        for l in text.splitlines():
            l = l.split("#")[0].strip()
            m = re.match(r"^([A-Za-z0-9][A-Za-z0-9._-]*)\s*(\[[^\]]*\])?\s*(==\s*([\w.!+-]+))?", l)
            if m and not l.startswith("-"):
                out.append(("PyPI", m.group(1), m.group(4)))
    elif base == "pyproject.toml":
        m = re.search(r"(?ms)^dependencies\s*=\s*\[(.*?)\]", text)
        if m:
            for s in re.findall(r"['\"]([^'\"]+)['\"]", m.group(1)):
                mm = re.match(r"^([A-Za-z0-9][A-Za-z0-9._-]*)\s*(\[[^\]]*\])?\s*(==\s*([\w.!+-]+))?", s)
                if mm:
                    out.append(("PyPI", mm.group(1), mm.group(4)))
    elif base == "setup.py":
        m = re.search(r"(?s)install_requires\s*=\s*\[(.*?)\]", text)
        if m:
            for s in re.findall(r"['\"]([^'\"]+)['\"]", m.group(1)):
                mm = re.match(r"^([A-Za-z0-9][A-Za-z0-9._-]*)\s*(==\s*([\w.!+-]+))?", s)
                if mm:
                    out.append(("PyPI", mm.group(1), mm.group(3)))
    elif base == "package.json":
        try:
            pj = json.loads(text)
        except Exception:
            pj = {}
        for sec in ("dependencies", "devDependencies", "optionalDependencies"):
            for n, v in (pj.get(sec) or {}).items():
                v = str(v)
                ver = v if re.match(r"^\d+\.\d+\.\d+([-+][\w.]+)?$", v) else None
                out.append(("npm", n, ver, v))
    elif base == "package-lock.json":
        try:
            pl = json.loads(text)
        except Exception:
            pl = {}
        for k, v in (pl.get("packages") or {}).items():
            if k and "node_modules/" in k and isinstance(v, dict) and v.get("version"):
                out.append(("npm", k.rsplit("node_modules/", 1)[-1], v["version"]))
    elif base == "go.mod":
        for mm in re.finditer(r"(?m)^\s*(?:require\s+)?([\w.-]+\.[\w.-]+/[^\s]+)\s+(v[\w.+-]+)", text):
            out.append(("Go", mm.group(1), mm.group(2)))

    seen = {(d["eco"], d["name"], d.get("version")) for d in rep.deps}
    for item in out:
        eco, name, ver = item[:3]
        if (eco, name, ver) in seen:
            continue
        seen.add((eco, name, ver))
        rep.deps.append({"eco": eco, "name": name, "version": ver, "file": path,
                         "spec": item[3] if len(item) > 3 else ver})
        pop = PYPI_POPULAR if eco == "PyPI" else NPM_POPULAR if eco == "npm" else []
        key = norm_py(name) if eco == "PyPI" else name.lower()
        if key not in pop:
            for p in pop:
                if len(p) >= 4 and lev1(key, p):
                    rep.add("MEDIUM", "TYPOSQUAT", "의존성",
                            "유명 패키지와 이름이 한 글자 다른 의존성: '%s' (혹시 '%s'?)" % (name, p), path,
                            detail="오타를 노린 위장 패키지(typosquatting)일 수 있습니다.")
                    break


# ─────────────────────────────── 소스 순회 ───────────────────────────────
def iter_zip(zpath_or_bytes):
    zf = zipfile.ZipFile(zpath_or_bytes if isinstance(zpath_or_bytes, str) else io.BytesIO(zpath_or_bytes))
    names = [i.filename for i in zf.infolist() if not i.is_dir()]
    prefix = ""
    tops = {n.split("/", 1)[0] for n in names}
    if len(tops) == 1 and all("/" in n for n in names):
        prefix = tops.pop() + "/"
    for info in zf.infolist():
        if info.is_dir():
            continue
        rel = info.filename[len(prefix):] if info.filename.startswith(prefix) else info.filename
        is_link = (info.external_attr >> 16) & 0o170000 == 0o120000
        yield rel, info.file_size, (lambda i=info: zf.open(i)), {"encrypted": bool(info.flag_bits & 1),
                                                                 "symlink": is_link}


def iter_dir(root):
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in dns if d != ".git"]
        for fn in fns:
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            try:
                size = os.path.getsize(full)
            except OSError:
                continue
            yield rel, size, (lambda p=full: open(p, "rb")), {"encrypted": False, "symlink": os.path.islink(full)}


def scan_source(rep, entries):
    for rel, size, opener, attrs in entries:
        rep.stats["files"] += 1
        rep.stats["bytes"] += size
        ext = ext_of(rel)
        base = rel.rsplit("/", 1)[-1]
        if attrs["symlink"]:
            rep.add("LOW", "SYMLINK", "기타", "심볼릭 링크 (저장소 밖 파일을 가리킬 수 있음)", rel)
            continue
        if attrs["encrypted"]:
            rep.add("HIGH", "ENCRYPTED_ZIP_ENTRY", "은닉", "암호화된 파일 항목", rel)
            continue
        try:
            with opener() as fh:
                head = fh.read(8192)
                kind = magic_kind(head, ext)
                is_bin = b"\x00" in head
                body = None
                if not is_bin and size <= MAX_TEXT_SCAN:
                    body = head + fh.read()
                sha = None
                if kind or ext in EXEC_EXT | PKG_EXT | DANGER_EXT:
                    if body is not None:
                        sha = hashlib.sha256(body).hexdigest()
                    elif size <= MAX_HASH_SIZE:
                        h = hashlib.sha256(head)
                        for chunk in iter(lambda: fh.read(1 << 20), b""):
                            h.update(chunk)
                        sha = h.hexdigest()
        except Exception as e:  # noqa
            rep.errors.append("%s 읽기 실패: %s" % (rel, e))
            continue

        # 실행파일/위험 확장자
        if kind:
            if ext and ext not in EXEC_EXT | PKG_EXT | NATIVE_OK_EXT:
                rep.add("CRITICAL", "DISGUISED_EXE", "바이너리",
                        "확장자를 위장한 실행파일 ('%s' 인데 실제로는 %s)" % (ext, kind), rel,
                        detail="이미지·문서 등으로 위장한 실행파일은 악성코드의 전형적인 은닉 방식입니다.")
            else:
                rep.add("HIGH", "PREBUILT_EXE", "바이너리", "미리 빌드된 실행파일 포함 (%s)" % kind, rel,
                        detail="소스로 내용을 검증할 수 없는 파일입니다. 출처가 확실하지 않다면 실행하지 마세요.")
            rep.binaries.append({"file": rel, "kind": kind, "size": size, "sha256": sha})
        elif ext in DANGER_EXT:
            rep.add("HIGH", "DANGER_EXT", "바이너리", "소스 저장소에 거의 없는 위험 형식 파일 (%s)" % ext, rel)
            rep.binaries.append({"file": rel, "kind": ext, "size": size, "sha256": sha})
        elif ext in PKG_EXT:
            rep.add("MEDIUM", "PREBUILT_PKG", "바이너리", "미리 빌드된 패키지/컴파일 파일 (%s)" % ext, rel)
            rep.binaries.append({"file": rel, "kind": ext, "size": size, "sha256": sha})
        elif ext in ARCH_EXT:
            if ext == ".zip" and size <= MAX_HASH_SIZE:
                try:
                    with opener() as fh:
                        inner = zipfile.ZipFile(io.BytesIO(fh.read()))
                        if any(i.flag_bits & 1 for i in inner.infolist()):
                            rep.add("HIGH", "PASSWORD_ARCHIVE", "은닉",
                                    "암호가 걸린 압축파일 (백신 검사를 피하려는 악성코드에 흔함)", rel)
                            continue
                except Exception:
                    pass
            rep.add("LOW", "ARCHIVE", "기타", "압축파일 포함 - 내부는 점검하지 않음", rel)
        if ext in (".bat", ".cmd", ".ps1", ".vbs", ".sh") and rel.count("/") == 0:
            rep.install_files.append(rel)

        if body is None:
            if not is_bin and size > MAX_TEXT_SCAN:
                rep.stats["skipped_large"] += 1
            continue
        rep.stats["scanned_text"] += 1
        text = body.decode("utf-8", errors="replace")
        if ext == ".ipynb":
            try:
                nb = json.loads(text)
                text = "\n".join("".join(c.get("source", [])) for c in nb.get("cells", []))
            except Exception:
                pass
        scan_text(rep, rel, text)
        check_install_hooks(rep, rel, text)
        collect_deps(rep, rel, text)
        if base.lower() in ("readme.md", "readme") and rel.count("/") == 0:
            if re.search(r"(?i)(password|비밀번호|암호)\s*[:：]\s*\S+", text) and re.search(r"(?i)\.(zip|rar|7z)\b", text):
                rep.add("HIGH", "README_ZIP_PASSWORD", "은닉",
                        "README 가 '암호 걸린 압축파일'을 받아 실행하라고 안내함", rel,
                        detail="악성 저장소가 백신 탐지를 피하려고 쓰는 대표적인 유도 문구입니다.")


def safe_extract(zbytes, dest):
    """압축 해제 (경로 탈출·심볼릭 링크 차단). 실행은 하지 않음."""
    zf = zipfile.ZipFile(io.BytesIO(zbytes))
    dest = os.path.abspath(dest)
    n = 0
    for info in zf.infolist():
        if (info.external_attr >> 16) & 0o170000 == 0o120000:
            continue
        target = os.path.abspath(os.path.join(dest, info.filename))
        if not target.startswith(dest + os.sep):
            continue
        if info.is_dir():
            os.makedirs(target, exist_ok=True)
            continue
        os.makedirs(os.path.dirname(target), exist_ok=True)
        try:
            with zf.open(info) as src, open(target, "wb") as out:
                out.write(src.read())
            n += 1
        except OSError:
            pass
    return n


# ─────────────────────────────── 보고서 ───────────────────────────────
ADVICE = [
    "이 도구는 '알려진 위험 패턴'을 찾는 정적 점검입니다. 결과가 깨끗해도 100% 안전을 보장하지 않습니다.",
    "설치는 점검한 바로 그 커밋(SHA)으로 고정해서 하세요. 점검 후 저장소가 바뀌면 결과는 무효입니다.",
    "'설치 시 실행되는 파일' 목록은 짧더라도 직접 열어 읽어보세요. 대부분의 공격은 여기서 일어납니다.",
    "npm 은 'npm install --ignore-scripts', pip 는 가능하면 'pip install --only-binary :all:' 로 설치 스크립트 실행을 막을 수 있습니다.",
    "처음 써보는 도구는 가상머신·Windows Sandbox·Docker 같은 격리 환경에서 먼저 실행해 보세요.",
    "README 가 '압축파일 암호', '백신 끄기', '관리자 권한 실행'을 요구하면 설치하지 마세요.",
]


VERDICT_COLOR = {"danger": "\033[97;41m", "warn": "\033[30;43m", "check": "\033[30;103m", "ok": "\033[97;42m"}
GRADE_SCALE = "0~14 설치 가능 · 15~34 조건부 설치 가능 · 35~59 격리 환경에서만 · 60+ 또는 치명 1개 이상 설치 금지"


def render_console(rep, out_html):
    a = rep.assess()
    print()
    print("=" * 70)
    print(" 설치 판단: %s %s %s   위험도 %d / 100" % (VERDICT_COLOR[a["cls"]], a["label"], RESET, a["risk"]))
    bar = int(a["risk"] / 100 * 40)
    print(" [" + "#" * bar + "." * (40 - bar) + "]")
    print(" " + a["summary"])
    print("=" * 70)
    if rep.meta:
        print("  %s  (커밋 %s, 스타 %s, 생성 %s)" % (rep.meta.get("저장소"), (rep.meta.get("커밋 SHA") or "")[:12],
                                             rep.meta.get("스타"), (rep.meta.get("생성일") or "")[:10]))
    print("  파일 %d개 (%.1f MB), 텍스트 검사 %d개, 의존성 %d개" % (
        rep.stats["files"], rep.stats["bytes"] / 1048576, rep.stats["scanned_text"], len(rep.deps)))
    print("-" * 70)
    print(" 판단 근거")
    for sign, text in a["reasons"]:
        print("   %5s  %s" % (sign, text[:110]))
    print("-" * 70)
    print(" 설치 전 할 일")
    for i, t in enumerate(a["todo"], 1):
        print("   %d. %s" % (i, t))
    print("-" * 70)
    print(" 세부 항목 (맥락 반영 후 '중간' 이상)")
    groups = {}                       # 같은 규칙·심각도는 한 줄로 묶어서 표시
    for f in rep.sorted_findings():
        if SEV_ORDER.index(f["severity"]) >= SEV_ORDER.index("MEDIUM"):
            groups.setdefault((f["severity"], f["title"]), []).append(f)
    if not groups:
        print("   없음")
    for i, ((sev, title), fs) in enumerate(groups.items()):
        if i >= 30:
            print("  ... (나머지는 HTML 보고서 참고)")
            break
        f = fs[0]
        hit = f["hits"][0] if f["hits"] else {}
        loc = f["file"] + (":%d" % hit["line"] if hit.get("line") else "")
        extra = "  (외 %d개 파일)" % (len(fs) - 1) if len(fs) > 1 else \
            "  (외 %d건)" % (f["count"] - 1) if f["count"] > 1 else ""
        print("%s[%s]%s %s" % (SEV_COLOR[sev], SEV_KO[sev], RESET, title))
        print("       %s%s" % (loc, extra))
        if hit.get("snippet"):
            print("       > " + hit["snippet"][:150])
    if rep.install_files:
        print("-" * 70)
        print(" 설치/빌드 시 실행될 수 있는 파일 (직접 읽어보세요):")
        for p in sorted(set(rep.install_files))[:20]:
            print("   - " + p)
    if rep.errors:
        print("-" * 70)
        for e in rep.errors[:10]:
            print(" ! " + e)
    print("-" * 70)
    print(" " + GRADE_SCALE)
    print(" 자세한 보고서: " + out_html)
    print()


def render_html(rep, target):
    e = html.escape
    a = rep.assess()
    v, vcls, score = a["label"], a["cls"], a["risk"]
    counts = {}
    for f in rep.findings.values():
        counts[f["severity"]] = counts.get(f["severity"], 0) + 1
    rows = []
    for f in rep.sorted_findings():
        hits = "".join("<div class='hit'><span class='ln'>%s</span><code>%s</code></div>" %
                       ("L%d" % h["line"] if h.get("line") else "", e(h.get("snippet") or ""))
                       for h in f["hits"] if h.get("snippet") or h.get("line"))
        more = "<div class='more'>외 %d건</div>" % (f["count"] - len(f["hits"])) if f["count"] > max(1, len(f["hits"])) else ""
        det = "<div class='det'>%s</div>" % e(f["detail"]) if f["detail"] else ""
        ctx = ""
        if f.get("context") and f["raw_severity"] != f["severity"]:
            ctx = "<div class='ctx'>↓ %s(으)로 판단 — 원래 '%s' → '%s'</div>" % (
                e(f["context"]), SEV_KO[f["raw_severity"]], SEV_KO[f["severity"]])
        rows.append("<tr class='s-%s'><td><span class='sev %s'>%s</span></td><td>%s</td>"
                    "<td><b>%s</b>%s%s<div class='file'>%s</div>%s%s</td></tr>" %
                    (f["severity"], f["severity"], SEV_KO[f["severity"]], e(f["category"]), e(f["title"]), ctx, det,
                     e(f["file"]), hits, more))
    reasons = "".join("<tr><td class='sign'>%s</td><td>%s</td></tr>" % (e(s), e(t)) for s, t in a["reasons"]) \
        or "<tr><td colspan=2>위험 신호 없음</td></tr>"
    todo = "".join("<li>%s</li>" % e(t) for t in a["todo"])
    meta = "".join("<tr><th>%s</th><td>%s</td></tr>" % (e(k), e(str(val))) for k, val in rep.meta.items()
                   if val not in (None, ""))
    inst = "".join("<li><code>%s</code></li>" % e(p) for p in sorted(set(rep.install_files)))
    bins = "".join("<tr><td><code>%s</code></td><td>%s</td><td>%s</td><td><code class='sha'>%s</code></td><td>%s</td></tr>" %
                   (e(b["file"]), e(b["kind"]), "{:,}".format(b["size"]), e(b.get("sha256") or ""),
                    e(b["virustotal"]) if b.get("virustotal") else
                    ("<a href='https://www.virustotal.com/gui/file/%s' target='_blank'>검사 결과 보기</a>" % e(b["sha256"])
                     if b.get("sha256") else ""))
                   for b in rep.binaries)
    vulns = "".join("<tr><td>%s</td><td><code>%s</code></td><td>%s</td><td>%s</td></tr>" %
                    (e(d["eco"]), e(d["name"] + "@" + d["version"]), e(d["file"]),
                     ", ".join("<a href='https://osv.dev/vulnerability/%s' target='_blank'>%s</a>" % (e(i), e(i))
                               for i in d["ids"][:8]) + (" 외 %d" % (len(d["ids"]) - 8) if len(d["ids"]) > 8 else ""))
                    for d in rep.dep_vulns)
    sha = rep.meta.get("커밋 SHA")
    pin = ""
    if sha and rep.meta.get("URL"):
        u = rep.meta["URL"]
        pin = ("<h2>점검한 버전으로 고정해 설치하기</h2><pre>git clone %s\ncd %s\ngit checkout %s</pre>"
               "<pre>pip install git+%s.git@%s        # Python 패키지인 경우\nnpm install --ignore-scripts github:%s#%s   # npm 패키지인 경우</pre>"
               % (e(u), e(u.rsplit("/", 1)[-1]), e(sha), e(u), e(sha), e(rep.meta.get("저장소", "")), e(sha)))
    advice = "".join("<li>%s</li>" % e(a) for a in ADVICE)
    errs = "".join("<li>%s</li>" % e(x) for x in rep.errors)
    chips = "".join("<span class='chip %s'>%s %d</span>" % (s, SEV_KO[s], counts.get(s, 0))
                    for s in reversed(SEV_ORDER))
    return """<!DOCTYPE html><html lang="ko"><head><meta charset="utf-8">
<title>소스 점검 보고서 - %(target)s</title>
<style>
:root{--bg:#f6f7f9;--card:#fff;--fg:#1d2330;--mut:#667085;--line:#e4e7ec}
@media (prefers-color-scheme:dark){:root{--bg:#14161a;--card:#1c1f25;--fg:#e6e8ec;--mut:#98a2b3;--line:#2d323b}}
body{margin:0;background:var(--bg);color:var(--fg);font:14px/1.6 "Malgun Gothic","Apple SD Gothic Neo",system-ui,sans-serif}
.wrap{max-width:1100px;margin:0 auto;padding:28px 20px 60px}
h1{font-size:22px;margin:0 0 4px}h2{font-size:17px;margin:32px 0 10px;padding-bottom:6px;border-bottom:1px solid var(--line)}
.sub{color:var(--mut);word-break:break-all}
.verdict{margin:20px 0;padding:18px 22px;border-radius:12px;color:#fff;display:flex;gap:18px;align-items:center}
.verdict .big{font-size:26px;font-weight:700}.verdict.danger{background:#c0262d}.verdict.warn{background:#d9640b}
.verdict.check{background:#b38600}.verdict.ok{background:#25803d}
.chip{display:inline-block;padding:2px 10px;border-radius:99px;margin:4px 6px 0 0;font-size:12px;background:var(--card);border:1px solid var(--line)}
table{width:100%%;border-collapse:collapse;background:var(--card);border:1px solid var(--line);border-radius:8px;overflow:hidden}
th,td{padding:8px 10px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}
.meta th{width:170px;color:var(--mut);font-weight:500}
.sev{display:inline-block;min-width:38px;text-align:center;padding:1px 8px;border-radius:6px;font-size:12px;font-weight:700;color:#fff}
.sev.CRITICAL{background:#c0262d}.sev.HIGH{background:#e5484d}.sev.MEDIUM{background:#c28a00}.sev.LOW{background:#3b82c4}.sev.INFO{background:#8a919c}
.file{color:var(--mut);font-family:Consolas,monospace;font-size:12px;word-break:break-all}
.det{font-size:13px;margin:2px 0}
.hit{display:flex;gap:8px;margin-top:4px}.ln{color:var(--mut);font-size:12px;min-width:44px;font-family:Consolas,monospace}
code,pre{font-family:Consolas,"D2Coding",monospace;font-size:12px}
.hit code{background:rgba(127,127,127,.12);padding:2px 6px;border-radius:4px;word-break:break-all;white-space:pre-wrap}
pre{background:var(--card);border:1px solid var(--line);padding:12px;border-radius:8px;overflow:auto}
.more{color:var(--mut);font-size:12px}.sha{font-size:11px;word-break:break-all}
#f{margin:6px 0 10px}label{margin-right:12px;cursor:pointer}
.verdict{gap:28px}.verdict .lbl{font-size:12px;opacity:.85}.gwrap{flex:1}.gtxt{font-size:15px}
.gauge{position:relative;height:12px;border-radius:6px;background:rgba(255,255,255,.3);margin:6px 0;overflow:hidden}
.gfill{height:100%%;background:#fff}.gauge i{position:absolute;top:0;bottom:0;width:2px;background:rgba(0,0,0,.35)}
.gsum{font-size:14px}.scale{color:var(--mut);font-size:12px;margin-top:-10px}
.todo li{margin:4px 0;font-size:15px}.reasons td{border-bottom:1px solid var(--line)}
.reasons .sign{width:52px;font-weight:700;font-family:Consolas,monospace;text-align:right}
.ctx{font-size:12px;color:#2f7d4a;margin:2px 0}summary{cursor:pointer;margin:32px 0 10px}
</style></head><body><div class="wrap">
<h1>GitHub 소스 설치 전 점검 보고서</h1>
<div class="sub">%(target)s · 점검 시각 %(now)s · repo_check %(ver)s</div>
<div class="verdict %(vcls)s"><div><div class="lbl">설치 판단</div><div class="big">%(v)s</div></div>
<div class="gwrap"><div class="gtxt">위험도 <b>%(score)d</b> / 100</div>
<div class="gauge"><div class="gfill" style="width:%(score)d%%"></div>
<i style="left:15%%"></i><i style="left:35%%"></i><i style="left:60%%"></i></div>
<div class="gsum">%(summary)s</div></div></div>
<div class="scale">%(scale)s</div>
<h2>설치 전 할 일</h2><ol class="todo">%(todo)s</ol>
<h2>판단 근거 <small class="sub">(이 점수가 나온 이유)</small></h2>
<table class="reasons">%(reasons)s</table>
<h2>저장소 정보</h2><table class="meta">%(meta)s</table>
<h2>설치·빌드 시 실행될 수 있는 파일</h2>
<ul>%(inst)s</ul>
<details><summary><h2 style="display:inline;border:0">세부 발견 항목 (전문가용, 클릭해서 펼치기)</h2></summary>
<div>%(chips)s</div>
<div id="f"><label><input type="checkbox" checked data-s="INFO"> 정보 항목 표시</label>
<label><input type="checkbox" checked data-s="LOW"> 낮음 항목 표시</label></div>
<table><thead><tr><th style="width:60px">심각도</th><th style="width:90px">분류</th><th>내용</th></tr></thead>
<tbody>%(rows)s</tbody></table></details>
<h2>의존성 취약점 (OSV.dev)</h2>
<table><thead><tr><th>생태계</th><th>패키지</th><th>선언 파일</th><th>취약점 ID</th></tr></thead><tbody>%(vulns)s</tbody></table>
<h2>바이너리 / 실행파일</h2>
<table><thead><tr><th>파일</th><th>종류</th><th>크기</th><th>SHA-256</th><th>VirusTotal</th></tr></thead><tbody>%(bins)s</tbody></table>
%(pin)s
<h2>꼭 알아둘 점</h2><ul>%(advice)s</ul>
%(errs)s
</div><script>
document.querySelectorAll('#f input').forEach(function(c){c.onchange=function(){
document.querySelectorAll('tr.s-'+c.dataset.s).forEach(function(r){r.style.display=c.checked?'':'none'})}});
</script></body></html>""" % {
        "target": e(target), "now": dt.datetime.now().strftime("%Y-%m-%d %H:%M"), "ver": VERSION,
        "vcls": vcls, "v": e(v), "score": score, "files": rep.stats["files"], "scanned": rep.stats["scanned_text"],
        "ndeps": len(rep.deps), "chips": chips, "meta": meta or "<tr><td>로컬 소스 (GitHub 정보 없음)</td></tr>",
        "inst": inst or "<li>없음</li>", "rows": "".join(rows) or "<tr><td colspan=3>발견 항목 없음</td></tr>",
        "vulns": vulns or "<tr><td colspan=4>알려진 취약점 없음 (또는 조회 생략)</td></tr>",
        "bins": bins or "<tr><td colspan=5>없음</td></tr>", "pin": pin, "advice": advice,
        "errs": ("<h2>점검 중 오류</h2><ul>%s</ul>" % errs) if errs else "",
        "summary": e(a["summary"]), "scale": e(GRADE_SCALE), "todo": todo, "reasons": reasons,
    }


# ─────────────────────────────── main ───────────────────────────────
def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    if os.name == "nt":
        os.system("")   # 윈도우 콘솔 색상 활성화

    ap = argparse.ArgumentParser(description="GitHub 공개 소스 설치 전 안전 점검 (코드를 실행하지 않는 정적 점검)")
    ap.add_argument("target", nargs="?", help="GitHub URL, owner/repo, 로컬 폴더 또는 zip 경로 (생략 시 입력받음)")
    ap.add_argument("--ref", help="점검할 브랜치/태그/커밋 (기본: 기본 브랜치)")
    ap.add_argument("--out", default=os.path.join(os.path.expanduser("~"), "repo_check_results"),
                    help="결과 저장 폴더 (기본: %%USERPROFILE%%\\repo_check_results)")
    ap.add_argument("--extract", action="store_true", help="점검 후 소스를 결과 폴더에 압축 해제 (실행은 안 함)")
    ap.add_argument("--offline", action="store_true", help="GitHub 평판·OSV 취약점 조회 생략")
    ap.add_argument("--max-mb", type=int, default=500, help="다운로드 최대 크기 MB (기본 500)")
    ap.add_argument("--open", action="store_true", help="완료 후 HTML 보고서 열기")
    args = ap.parse_args()
    if not args.target:
        try:
            args.target = input("점검할 GitHub URL / owner/repo / 폴더 / zip 경로: ").replace("﻿", "").replace("\x00", "").strip().strip('"')
        except (EOFError, KeyboardInterrupt):
            return 3
        if not args.target:
            print("입력이 없습니다.")
            return 3

    rep = Report()
    gh = parse_github_target(args.target)
    zbytes = None
    try:
        if gh:
            owner, repo, ref = gh
            ref = args.ref or ref
            name = "%s_%s" % (owner, repo)
            print("[1/4] GitHub 저장소 정보 확인: %s/%s" % (owner, repo))
            sha = None
            if not args.offline:
                try:
                    sha = check_metadata(rep, owner, repo, ref)
                except urllib.error.HTTPError as ex:
                    if ex.code == 404:
                        print("  저장소를 찾을 수 없습니다 (비공개이거나 삭제됨).")
                        return 3
                    rep.errors.append("GitHub API 오류 %s (요청 한도 초과 시 GITHUB_TOKEN 환경변수 설정)" % ex.code)
            print("[2/4] 소스 내려받기 (커밋 %s)" % (sha or ref or "기본 브랜치")[:12])
            zurl = "https://codeload.github.com/%s/%s/zip/%s" % (owner, repo, sha or ref or "HEAD")
            zbytes = http_get(zurl, accept="*/*", timeout=300, max_bytes=args.max_mb * 1024 * 1024)
            entries = iter_zip(zbytes)
            display = "https://github.com/%s/%s" % (owner, repo)
        elif os.path.isdir(args.target):
            name = os.path.basename(os.path.abspath(args.target).rstrip("\\/")) or "local"
            print("[1/4] 로컬 폴더: " + args.target)
            entries = iter_dir(args.target)
            display = os.path.abspath(args.target)
        elif os.path.isfile(args.target) and zipfile.is_zipfile(args.target):
            name = os.path.splitext(os.path.basename(args.target))[0]
            print("[1/4] 로컬 zip: " + args.target)
            with open(args.target, "rb") as fh:
                zbytes = fh.read()
            entries = iter_zip(zbytes)
            display = os.path.abspath(args.target)
        else:
            print("대상을 알 수 없습니다: GitHub URL, owner/repo, 폴더, zip 중 하나를 입력하세요.")
            return 3

        print("[3/4] 정적 점검 중 (코드는 실행하지 않습니다)")
        scan_source(rep, entries)

        if not args.offline:
            print("[4/4] 의존성 취약점·악성 패키지 조회 (OSV.dev, %d개)" % len(rep.deps))
            try:
                osv_query(rep, rep.deps[:3000])
            except Exception as ex:  # noqa
                rep.errors.append("OSV 조회 실패: %s" % ex)
            vt_lookup(rep)
        else:
            print("[4/4] 온라인 조회 생략 (--offline)")
    except KeyboardInterrupt:
        print("\n중단됨")
        return 3
    except Exception as ex:  # noqa
        print("점검 실패: %s" % ex)
        return 3

    stamp = dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    outdir = os.path.join(args.out, "%s_%s" % (re.sub(r"[^\w.-]", "_", name), stamp))
    os.makedirs(outdir, exist_ok=True)
    out_html = os.path.join(outdir, "report.html")
    with open(out_html, "w", encoding="utf-8") as fh:
        fh.write(render_html(rep, display))
    v, _, score, code = rep.verdict()
    with open(os.path.join(outdir, "report.json"), "w", encoding="utf-8") as fh:
        json.dump({"target": display, "verdict": v, "risk": score, "assessment": rep.assess(), "meta": rep.meta, "stats": rep.stats,
                   "install_files": sorted(set(rep.install_files)), "findings": rep.sorted_findings(),
                   "binaries": rep.binaries, "dependencies": rep.deps, "dependency_vulns": rep.dep_vulns,
                   "errors": rep.errors}, fh, ensure_ascii=False, indent=2)
    if zbytes is not None and gh:
        with open(os.path.join(outdir, "source.zip"), "wb") as fh:
            fh.write(zbytes)
    if args.extract and zbytes is not None:
        n = safe_extract(zbytes, os.path.join(outdir, "src"))
        print("  소스 %d개 파일을 %s 에 풀었습니다 (실행하지 않음)" % (n, os.path.join(outdir, "src")))

    render_console(rep, out_html)
    if args.open:
        try:
            if os.name == "nt":
                os.startfile(out_html)  # noqa
            else:
                import webbrowser
                webbrowser.open("file://" + out_html)
        except Exception:
            pass
    return code


if __name__ == "__main__":
    sys.exit(main())
