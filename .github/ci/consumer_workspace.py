"""Shared setup for standalone Lake consumer workspaces."""
import json
import os
from pathlib import Path
import subprocess


def isolated_lake_env():
    env = os.environ.copy()
    # Lake may construct these for its workspace. None comes from the calling
    # shell; any developer or checkout overlays on them must stay out.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    return env


def link_pinned_git_cache(source, consumer, cache, env):
    """Reuse exactly the pinned Git providers, not local path packages."""
    manifest = json.loads((source / "lake-manifest.json").read_text())
    packages = consumer / ".lake/packages"
    packages.mkdir(parents=True)
    for dependency in manifest["packages"]:
        name = dependency["name"]
        candidate = cache / name
        if dependency["type"] != "git" or not candidate.is_dir():
            continue
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=candidate, env=env, text=True
        ).strip()
        if revision != dependency["rev"]:
            raise ValueError(f"{name}: cache revision {revision}, expected {dependency['rev']}")
        tracked = subprocess.check_output(
            ["git", "--no-optional-locks", "status", "--porcelain", "--untracked-files=no",
             "--ignore-submodules=none"],
            cwd=candidate, env=env, text=True,
        )
        if tracked:
            raise ValueError(f"{name}: cached Git provider has tracked changes")
        (packages / name).symlink_to(candidate.resolve(), target_is_directory=True)


def check_compiled_closure(build: Path, expected, label):
    """Require exactly the expected nonempty OpenTuring .olean set."""
    actual = {".".join(path.relative_to(build).with_suffix("").parts)
              for path in (build / "OpenTuring").rglob("*.olean") if path.is_file()}
    if not expected or actual != expected:
        raise RuntimeError(f"{label}: expected a nonempty exact OpenTuring closure; "
                           f"unexpected {sorted(actual - expected)}, missing {sorted(expected - actual)}")
    return len(actual)
