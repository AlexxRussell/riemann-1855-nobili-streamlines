"""Rebuild the meridian proof and check the two frozen conclusions.

Requires Python 3.10+, Git, the Lean 4.33.1 release and its matching Mathlib.
Use --packages to select an existing Lake packages directory. The default
is the .lake/packages directory inside this Lean project. This program
neither downloads files nor modifies the supplied dependency checkouts.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "src"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PACKAGES = {
    "mathlib": MATHLIB,
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
}
FROZEN = {
    "frozen-type.txt": "12ef4710030f48d8d0921212c94396bda6f095b530775b6326582e4fd4c72a4c",
    "frozen-graph.txt": "a43997fe6a5943e3664b2c7d2f674cc5d02d836f5edb79113c2747f1657b7515",
    "src/Nobili/Meridian.lean": "889df24720f81bda17b65f84b362abe97248bbe07acc5cf5a2da0a627cdbf119",
}
MODULES = ["Nobili." + n for n in (
    "Defs Base Compact Attainment Small Barrier Jets Variation Comparison Smooth Estimates "
    "Escape Dilation Positive Strong Propagation Main Vertical Curvature Current Stokes "
    "Remainder Wall Minimum Signs Meridian Lift Section Graphs"
).split()] + ["Nobili"]
THEOREMS = [
    "Nobili.midpoint_bound", "Nobili.trace_strong_min", "Nobili.strict_curvature",
    "Nobili.Current.harmonic", "Nobili.Current.profile", "Nobili.Current.strict",
    "Nobili.StokesStream.current", "Nobili.StokesStream.signs", "Nobili.level_identity",
    "Nobili.riemann_nobili", "Nobili.no_inflections", "Referee.sign", "Referee.graph",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def freeze():
    for name, expected in FROZEN.items():
        require(sha(HERE / name) == expected, "Frozen statement or definition changed in " + name)


def sources():
    return {p.relative_to(SOURCE).as_posix(): sha(p) for p in SOURCE.rglob("*.lean")}


def dependency_paths(packages):
    paths = []
    for name, expected in PACKAGES.items():
        checkout = (packages / name).resolve()
        require((checkout / ".git").exists(), f"Missing checkout of {name}. See README.md.")
        out = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True)
        require(out.strip() == expected, f"Unexpected revision of {name}")
        subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=checkout, check=True)
        folder = checkout / ".lake/build/lib/lean"
        require(folder.is_dir(), f"Build or fetch the olean cache for {name}.")
        require(not any((folder / n).exists() for n in ("Nobili", "Nobili.olean", "Referee.olean")),
                f"Unexpected project module under {name}.")
        paths.append(folder)
    return paths


def referee():
    sign = (HERE / "frozen-type.txt").read_text().strip()
    graph = (HERE / "frozen-graph.txt").read_text().strip()
    return ("import Nobili\n\nopen Filter Topology\nnamespace Referee\n" +
            "theorem sign : " + sign + " := Nobili.riemann_nobili\n" +
            "theorem graph : " + graph + " := @Nobili.no_inflections\n" +
            "end Referee\n\n" + "".join(f"#print axioms {name}\n" for name in THEOREMS))


def check_axioms(report):
    for name in THEOREMS:
        hits = re.findall(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", report)
        independent = f"'{name}' does not depend on any axioms" in report
        require(independent or len(hits) == 1, "Axiom report missing for " + name)
        for hit in hits:
            axioms = {s.strip() for s in hit.split(",") if s.strip()}
            require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {axioms - ALLOWED}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean 4.33.1 bin directory")
    parser.add_argument("--packages", type=Path, default=HERE / ".lake/packages")
    args = parser.parse_args()
    freeze()
    before = sources()
    require(set(before) == {m.replace(".", "/") + ".lean" for m in MODULES}, "Source inventory")
    bindir = args.bin
    if bindir is None:
        lean = shutil.which("lean")
        require(lean, "Select the release with --bin.")
        prefix = subprocess.check_output([lean, "--print-prefix"], cwd=HERE, text=True)
        bindir = Path(prefix.strip()) / "bin"
    bindir = bindir.resolve()
    packages = args.packages.resolve()
    paths = dependency_paths(packages)
    print("Mathlib", MATHLIB, flush=True)
    with tempfile.TemporaryDirectory(prefix="nobili-check-") as td:
        root = Path(td).resolve()
        env = os.environ.copy()
        env.pop("LEAN_SYSROOT", None)
        env["PATH"] = str(bindir) + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *paths]))
        env["LEAN_NUM_THREADS"] = "1"

        def run(tool, *params):
            print(tool, *params, flush=True)
            proc = subprocess.run([bindir / tool, *params], cwd=root, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=7200)
            if proc.stdout:
                print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            return proc.stdout

        version = run("lean", "--version")
        require("version 4.33.1," in version and "Release" in version and COMMIT in version,
                "This proof requires the identified stock Lean release.")

        def build(base, module):
            rel = Path(*module.split("."))
            out = (root / rel).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            return run("lean", "-j2", "-DwarningAsError=true", "-R", base, "-o", out,
                       (base / rel).with_suffix(".lean"))

        for name in MODULES:
            build(SOURCE, name)
        (root / "Referee.lean").write_text(referee())
        check_axioms(build(root, "Referee"))
        # The normal mode visits every new module under a specified prefix.
        out = run("leanchecker", "-v", "Nobili", "Referee")
        seen = set(re.findall(r"(?m)^replaying ([\w.]+)$", out))
        require(seen == set(MODULES + ["Referee"]), "Module replay inventory")
        for mod in ("Nobili", "Referee"):
            run("leanchecker", "-v", "--fresh", mod)
        require(sources() == before, "Sources changed during verification.")
        freeze()
        require(dependency_paths(packages) == paths, "Dependency paths changed.")
    print("PASS. All modules rebuilt, both literal statements checked, both roots replayed.")


if __name__ == "__main__":
    main()
