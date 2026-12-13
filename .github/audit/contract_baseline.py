"""Fetch or recompute the successful contract report for an exact base commit.

This optional comparison never substitutes for compiling and auditing current
sources. Missing/expired artifacts are reported explicitly in CI and JSON.
GitHub REST reference: https://docs.github.com/en/rest/actions/artifacts
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

from contract_report import parse_report


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, target):
        return None


def request(path, token):
    headers = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    if token:
        headers["Authorization"] = "Bearer " + token
    return urllib.request.Request("https://api.github.com/" + path, headers=headers)


def fetch(repository, base, token):
    query = urllib.parse.urlencode({"head_sha": base, "event": "push", "status": "success", "per_page": 100})
    with urllib.request.urlopen(request(f"repos/{repository}/actions/workflows/check.yml/runs?{query}", token), timeout=30) as response:
        runs = json.load(response)["workflow_runs"]
    for run in runs:
        if run["head_sha"] != base:
            continue
        with urllib.request.urlopen(request(f"repos/{repository}/actions/runs/{run['id']}/artifacts?per_page=100", token), timeout=30) as response:
            artifacts = json.load(response)["artifacts"]
        for artifact in artifacts:
            if artifact["name"] != "public-contracts" or artifact["expired"]:
                continue
            # GitHub redirects to signed artifact storage. Never forward the API
            # Authorization header to that different host.
            opener = urllib.request.build_opener(NoRedirect)
            try:
                response = opener.open(request(f"repos/{repository}/actions/artifacts/{artifact['id']}/zip", token), timeout=30)
            except urllib.error.HTTPError as redirect:
                if redirect.code != 302:
                    raise
                location = redirect.headers["Location"]
                if urllib.parse.urlsplit(location).scheme != "https":
                    raise ValueError("Artifact download was not HTTPS")
                response = urllib.request.urlopen(location, timeout=30)
            with response:
                archive = response.read()
            with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
                # Read only the requested JSON member; never extract archive paths.
                content = bundle.read("public-contracts.json")
                parse_report(content)
            return content, {"status": "available", "base_commit": base, "run": run["id"], "artifact": artifact["id"]}
    return None, {"status": "no_successful_base_artifact", "base_commit": base}


def recompute(base, root):
    """Audit an isolated checkout, supporting both historical tool layouts."""
    git = ["git", "-C", str(root)]
    if subprocess.run([*git, "cat-file", "-e", f"{base}^{{commit}}"]).returncode:
        subprocess.run([*git, "fetch", "--no-tags", "--depth=1", "origin", base], check=True)
    temp_root = Path(tempfile.gettempdir()).resolve()
    if temp_root.is_relative_to(root.resolve()):
        temp_root = root.resolve().parent
    with tempfile.TemporaryDirectory(prefix="openturing-contract-base-", dir=temp_root) as directory:
        work = Path(directory) / "base"
        subprocess.run(["git", "clone", "--quiet", "--local", "--no-checkout", str(root), str(work)],
                       check=True)
        subprocess.run(["git", "-C", str(work), "checkout", "--quiet", "--detach", base], check=True)
        driver = work / ".github/audit/module_contracts.py"
        planner = work / ".github/ci/publication.py"
        if not driver.is_file():
            driver = work / ".github/checks/module-contracts.py"
            planner = work / ".github/ci.py"
        if not driver.is_file() or not planner.is_file():
            raise ValueError("Exact base does not include component contract tooling")
        env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")
        for key in ("GITHUB_TOKEN", "LEAN_PATH", "LEAN_SRC_PATH"):
            env.pop(key, None)
        # The checked-out revision owns its default targets, including across package renames.
        for command in (["python3", str(planner), "mathlib", "."], ["lake", "build"],
                        ["lake", "env", "python3", str(driver)]):
            subprocess.run(command, cwd=work, env=env, check=True)
        content = (work / ".lake/reports/public-contracts.json").read_bytes()
        parse_report(content)
        return content


def before_documentation(base):
    """Find the last non-prose first parent. Never cross a change to build inputs."""
    files = ["--", ".", ":(exclude)*.md",
             *[f":(exclude,glob)**/paper/**/*.{ext}" for ext in ("tex", "pdf", "bib")]]
    result = subprocess.run(["git", "log", "-1", "--first-parent", "--format=%H", base, *files],
                            capture_output=True, text=True)
    candidate = result.stdout.strip()
    if result.returncode or candidate == base or not re.fullmatch(r"[0-9a-f]{40}", candidate):
        return None
    if subprocess.run(["git", "diff", "--quiet", candidate, base, *files]).returncode:
        return None
    return candidate


def fetch_baseline(repository, base, token):
    content, status = fetch(repository, base, token)
    if content is None and (candidate := before_documentation(base)):
        content, status = fetch(repository, candidate, token)
        status.update(base_commit=base, artifact_commit=candidate)
    return content, status


def describe(status):
    message = "Contract baseline: " + status["status"].replace("_", " ")
    if "artifact_status" in status:
        message += " (artifact lookup: " + status["artifact_status"].replace("_", " ") + ")"
    if "http_status" in status:
        message += f" (HTTP {status['http_status']})"
    if "artifact_commit" in status:
        message += (f". Checked {status['artifact_commit']} because only documentation"
                    f" changed between that commit and {status['base_commit']}")
    return message + "."


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("--output", type=Path, default=Path(".lake/reports/baseline/public-contracts.json"))
    parser.add_argument("--recompute-missing", action="store_true",
                        help="build and audit the exact base when its artifact is unavailable")
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.unlink(missing_ok=True)
    repository = os.environ.get("GITHUB_REPOSITORY", "")
    content = None
    if not re.fullmatch(r"[0-9a-f]{40}", args.base) or args.base == "0" * 40:
        status = {"status": "base_commit_unavailable"}
    elif not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        status = {"status": "repository_unavailable", "base_commit": args.base}
    else:
        try:
            content, status = fetch_baseline(repository, args.base, os.environ.get("GITHUB_TOKEN", ""))
        except urllib.error.HTTPError as error:
            status = {"status": "artifact_api_unavailable", "http_status": error.code, "base_commit": args.base}
        except (urllib.error.URLError, TimeoutError):
            status = {"status": "artifact_network_unavailable", "base_commit": args.base}
        except (KeyError, ValueError, zipfile.BadZipFile):
            status = {"status": "artifact_invalid", "base_commit": args.base}
    if content is None and args.recompute_missing and "base_commit" in status:
        artifact_status = status["status"]
        try:
            content = recompute(args.base, Path(__file__).resolve().parents[2])
            status = {"status": "recomputed_exact_base", "base_commit": args.base,
                      "artifact_status": artifact_status}
        except (OSError, subprocess.CalledProcessError, ValueError) as error:
            status = {"status": "base_recomputation_failed", "base_commit": args.base,
                      "artifact_status": artifact_status, "reason": str(error)}
    if content is not None:
        args.output.write_bytes(content)
        status["report_sha256"] = hashlib.sha256(content).hexdigest()
    args.output.with_name("status.json").write_text(json.dumps(status, indent=2) + "\n")
    print(describe(status))
