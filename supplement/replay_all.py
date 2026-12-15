"""Re-run the packaged programs and compare their output with the shipped logs.

Usage, from the top folder of the supplement:
    python -B replay_all.py               # runs everything estimated at <= 15 minutes
    python -B replay_all.py --budget 120  # raise the per-run limit (minutes)
    python -B replay_all.py --all         # runs everything (several runs take hours)
    python -B replay_all.py --only check_binary   # runs the entries whose name contains the text

Timings in the logs (e.g. "(2.6s)", "seconds=1241.2", "real 0m15s") are masked before comparing,
because they depend on the machine. A run is MATCH if the masked output equals the masked log.
Python 3.12; the programs in referee/reciprocal-referee also need numpy and scipy (HiGHS MILP).
The complete t2_digit.py run is included with --all or a per-run budget of at least 250 minutes.
"""
import re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent

# (folder, arguments, log, estimated minutes from the shipped log)
MANIFEST = [
    ("codex", ["replay.py"], None, 30),
    ("codex/deletion", ["deletion.py"], "deletion.log", 30),
    ("codex/deletion", ["witness.py"], "witness.log", 30),
    ("codex/frame", ["frame_exact.py"], "frame_exact.log", 1),
    ("referee", ["check_102.py"], "check_102.log", 1),
    ("referee", ["check_binary.py", "1"], "check_binary.log", 1),
    ("referee", ["check_binary.py", "2", "3"], "check_binary_parts23.log", 1),
    ("referee", ["check_witnesses.py"], "check_witnesses.log", 1),
    ("referee", ["check_spectrum.py"], "check_spectrum.log", 10),
    ("referee", ["check_104.py"], "check_104.log", 10),
    ("referee", ["check_104_nolemma.py", "--fast", "9", "10"], "check_104_nolemma_fast.log", 40),
    ("referee", ["check_104_nolemma.py", "2", "3", "4", "5", "6", "7", "8", "9"], "check_104_nolemma_k2to9.log", 5),
    ("referee/deletion-referee", ["selftest.py"], "selftest.log", 1),
    ("referee/deletion-referee", ["lemma_bruteforce.py"], "lemma_bruteforce.log", 1),
    ("referee/deletion-referee", ["lemma_bruteforce.py", "2", "300"], "lemma_bruteforce_seed2.log", 1),
    ("referee/deletion-referee", ["direct.py", "11"], "direct11.log", 1),
    ("referee/deletion-referee", ["direct.py", "12"], "direct12.log", 340),
    ("referee/deletion-referee", ["m11_family.py"], "m11_family.log", 340),
    ("referee/reciprocal-referee", ["t1_monotone.py"], "t1_monotone.log", 390),
    ("referee/reciprocal-referee", ["t2_digit.py"], "t2_digit.log", 250),
]

TIME = [
    (re.compile(r"seconds([= ])\d+(?:[.,]\d+)?"), r"seconds\1<t>"),
    (re.compile(r"\b\d+(?:[.,]\d+)?\s?s\b"), "<t>s"),
    (re.compile(r"\b\d+m\d+(?:[.,]\d+)?s\b"), "<t>"),
]

def mask(text):
    out = []
    for line in text.replace("\r\n", "\n").splitlines():
        if re.match(r"^(real|user|sys)\s", line):
            continue
        for pat, rep in TIME:
            line = pat.sub(rep, line)
        out.append(line.rstrip())
    while out and not out[-1]:
        out.pop()
    return out

def main():
    budget = 10**9 if "--all" in sys.argv else 15
    if "--budget" in sys.argv:
        budget = float(sys.argv[sys.argv.index("--budget") + 1])
    only = sys.argv[sys.argv.index("--only") + 1] if "--only" in sys.argv else None
    bad = 0
    for folder, args, log, est in MANIFEST:
        name = f"{folder}/{' '.join(args)}"
        if only and only not in name:
            continue
        if est > budget:
            print(f"SKIP   {name}  (about {est} min; use --all)")
            continue
        t0 = time.time()
        p = subprocess.run([sys.executable, "-B", *args], cwd=HERE / folder,
                           capture_output=True, text=True)
        dt = time.time() - t0
        if p.returncode != 0:
            bad += 1
            print(f"FAIL   {name}  exit {p.returncode}  ({dt:.0f}s)")
            print("       " + (p.stderr.strip().splitlines() or [""])[-1])
            continue
        if log is None:
            print(f"OK     {name}  ({dt:.0f}s)")
            continue
        got, want = mask(p.stdout), mask((HERE / folder / log).read_text(encoding="utf-8"))
        if got == want:
            print(f"MATCH  {name}  ({dt:.0f}s)")
        else:
            bad += 1
            i = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b),
                     min(len(got), len(want)))
            print(f"DIFF   {name}  first difference at line {i + 1}")
            print(f"       got : {got[i] if i < len(got) else '<end>'}")
            print(f"       log : {want[i] if i < len(want) else '<end>'}")
    print("ALL MATCH" if bad == 0 else f"{bad} run(s) failed or differ")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
