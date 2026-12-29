"""Verify all six project libraries with Lean, two replays and negative controls.

Run from formal with python3 -B check_completion.py --clean --paranoid.
A clean build reuses the pinned Mathlib dependencies only.
"""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LIBS = ("EarlyColors", "Growth", "Refined", "CoreClique", "SplitBound", "Completion")
FILES = ["Completion.lean", "CompletionStatements.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "EarlyColors.lean", "Growth.lean",
         "Refined.lean", "CoreClique.lean", "SplitBound.lean", "SplitBoundStatements.lean", "check_completion.py"]
SOURCES = sorted(f for d in LIBS for f in (ROOT / d).glob("*.lean"))


def run(root, args, data=None, expect=0):
    print("$", *args, flush=True)
    proc = subprocess.run(args, cwd=root, input=data, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    if proc.returncode != expect:
        raise RuntimeError(f"Unexpected exit code {proc.returncode} for {args}")
    return proc.stdout


def check(root, paranoid):
    for path in [*(ROOT / file for file in FILES), *SOURCES]:
        rel = path.relative_to(ROOT)
        p = root / rel
        if not p.is_file() or path.read_bytes() != p.read_bytes():
            raise ValueError(f"Missing or changed file {rel}")
        print(hashlib.sha256(p.read_bytes()).hexdigest(), rel)
        if p.suffix == ".lean" and re.search(
            r"\b(sorry|sorryAx|admit|axiom|native_decide|opaque|implemented_by|extern|unsafe|run_tac)\b",
            p.read_text()
        ):
            raise ValueError(f"Review source {rel}")
    run(root, ["lean", "--version"])
    build = run(root, ["lake", "build", *LIBS])
    if "declaration uses 'sorry'" in build:
        raise ValueError("Incomplete proof")
    run(root, ["lake", "env", "lean", "CompletionStatements.lean"])
    names = []
    for path in sorted(f for d in LIBS for f in (root / d).glob("*.lean")):
        scope = []
        for line in path.read_text().splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end "):
                if scope.pop() != line.split()[1]:
                    raise ValueError("Unmatched namespace")
            elif m := re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) ([^ (:{]+)", line):
                names.append(".".join([*scope, m[1]]))
        if scope:
            raise ValueError("Unclosed namespace")
    required = {"EarlyColors.SplitBound." + t for t in
                ("V.cost", "construction", "upper", "obstruction", "no_small_defect")}
    required.add("EarlyColors.Graph.Growth.CoreClique.hard_clique")
    required.update("EarlyColors.Paper." + n for n in
                    ("main_bounds", "limits_m", "limits_M", "limit_full", "deficit", "with_clique",
                     "prices", "limits_original", "sandwich", "theta", "minimum_three", "minimum_three_all", "sandwich_of_drop", "extremal_iff", "prescribe", "precolour"))
    for ns, results in (
        ("Flex", "universal barrier joint sandwichStar starLower gap23 gaps threeStar conditional limits_m limits_M limits_original"),
        ("Graph", "fixed_prefix Schedule.balance introduction_count Trace.schedule"),
        ("Graph.Growth", "Book.witness_set investigate Book.pairCover Book.weightedBound Study.lowpair_bound Study.mixed_bound Study.lowpair_finite pair_liminf Study.capacity Study.concentration Study.other_side Study.square Study.data beta_lower sharp prefix_estimate edge_direction redirect Book.allocate Study.trip_count Study.holes Study.extract Allocation.private_pairs trim_small family_limit Family.links Family.deficit Family.total_errors rigid_triples all_used pair_labels Family.free_count Family.forced forced_clique Opening.twice Sheet.spent Sheet.high high_clique Escape.conflict TopPairs.shift TopPairs.before_bound Family.joined Joined.pattern Joined.totals Joined.merge joint_clique Strong.change Strong.late Strong.Stage.clique Strong.build Strong.sides Strong.result strong_core extremal_structure clique_boundary minimum_cliques"),
        ("Graph.Sync", "first_hit ranked_cut Hit.alternatives Hit.second_or_third Hit.unique_pair Hit.prefix_length delay_inequality Hit.minimum_turn synchronized sufficient"),
        ("Delay", "arbitrary V.maximal V.position"),
    ):
        required.update(f"EarlyColors.{ns}.{name}" for name in results.split())
    if not required.issubset(names) or len(names) != len(set(names)):
        raise ValueError("Incomplete or ambiguous inventory")
    code = "".join("import " + lib + "\n" for lib in LIBS) + "".join("#print axioms " + n + "\n" for n in names)
    audit = run(root, ["lake", "env", "lean", "--stdin"], data=code)
    for n in names:
        hit = re.search("'" + re.escape(n) + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", audit)
        if not hit:
            raise ValueError("Missing axiom data for " + n)
        uses = {x.strip() for x in (hit[1] or "").split(",") if x.strip()}
        if uses - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected dependencies for {n} {uses}")
    print(f"Checked {len(names)} named theorems across all six libraries.")
    # In fresh mode leanchecker replays one module with its entire transitive
    # closure, starting from an empty environment. Check the closure first.
    covered = set()
    def visit(path):
        if path in covered or not path.is_file():
            return
        covered.add(path)
        for mod in re.findall(r"^(?:public )?import ([A-Za-z0-9._]+)", path.read_text(), re.M):
            visit(root / (mod.replace(".", "/") + ".lean"))
    visit(root / "Completion.lean")
    expected = {root / p.relative_to(ROOT) for p in SOURCES} | {root / (lib + ".lean") for lib in LIBS}
    if not expected <= covered:
        raise ValueError(f"Uncovered modules {expected - covered}")
    print(f"Completion covers all {len(expected)} project modules, including their imports.")
    run(root, ["lake", "env", "leanchecker", "--fresh", "-v", "Completion"])
    if paranoid:
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip())
        run(root, ["lake", "env", str(prefix / "bin/leanchecker-paranoid"), "--fresh", "-v", "Completion"])
    print("Negative controls. Only lines 4 to 8 should be rejected.")
    control = """import Completion
open EarlyColors.SplitBound
example : (173:ℕ)*173 ≤ 3*10000 ∧ 3*10000 < 174*174 := by decide
example : (432 : ℕ) ≤ 431 := by decide
example : (4*10000+4 : ℕ) ≤ (173+2*2+22)*(173+2*2+22) := by decide
example : (2 : Fin 9) ∈ (EarlyColors.Example.g false).N 0 := by decide
example : (2:ℤ)*1*2 - 2*1^2 = 2*1*2 - 3*1^2 := by decide
example : EarlyColors.Delay.V.turn ⟨4,5,false,by decide,by decide,by decide⟩ = 6 := by decide
"""
    print(control)
    rejected = run(root, ["lake", "env", "lean", "--stdin"], data=control, expect=1)
    if re.findall(r"<stdin>:(\d+):\d+: error:", rejected) != ["4", "5", "6", "7", "8"] or rejected.count("is false") != 5:
        raise ValueError("Unexpected control result")
    print("PASS. All requested checks succeeded. All five negative controls rejected.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paranoid", action="store_true")
    parser.add_argument("--clean", action="store_true")
    args = parser.parse_args()
    if not args.clean:
        check(ROOT, args.paranoid)
        return
    if not (ROOT / ".lake/packages/mathlib").is_dir():
        raise FileNotFoundError("Fetch the pinned dependencies with Lake first.")
    with tempfile.TemporaryDirectory(prefix="early-colors-build-") as temp:
        dest = Path(temp)
        for file in FILES:
            shutil.copyfile(ROOT / file, dest / file)
        for d in LIBS:
            (dest / d).mkdir()
        for file in SOURCES:
            shutil.copyfile(file, dest / file.relative_to(ROOT))
        (dest / ".lake").mkdir()
        (dest / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
        print("Fresh project build. Using only external dependencies from .lake/packages.")
        check(dest, args.paranoid)


if __name__ == "__main__":
    main()
