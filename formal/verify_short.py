"""Check all named theorems added to ShortBounds.lean (standard library only)."""
from pathlib import Path
import hashlib
import re
import subprocess
import os
import tempfile


def statements(path):
    scope = []
    names = []
    text = path.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|opaque|implemented_by|extern|unsafe|run_tac)\b', text):
        raise ValueError('Unexpected declaration in ShortBounds.lean')
    for line in text.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif line.startswith("end "):
            if scope.pop() != line.split()[1]:
                raise ValueError("Unmatched namespace")
        elif match := re.match(r'^(?:@\[simp\] )?(?:theorem|lemma) ([^ (:{]+)', line):
            names.append(".".join([*scope, match[1]]))
    if scope or len(names) != 80 or len(set(names)) != len(names):
        raise ValueError(f"Check declaration list ({len(names)} names)")
    return names


def check():
    path = Path(__file__).resolve().with_name('ShortBounds.lean')
    names = statements(path)
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name)
    commands = 'import ShortBounds\n' + ''.join(f'#print axioms {n}\n' for n in names)
    result = subprocess.run(['lean', '--stdin'], input=commands, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end='')
    result.check_returncode()
    for name in names:
        found = re.search("'" + re.escape(name) + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", result.stdout)
        if not found:
            raise ValueError(name)
        deps = {t.strip() for t in (found[1] or '').split(',') if t.strip()}
        if deps - {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError((name, deps))
    print(f"Checked {len(names)} named theorems in ShortBounds.lean.")


def main():
    root = Path(__file__).resolve().parent
    os.chdir(root)
    path = root / 'ShortBounds.lean'
    statements(path)
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    with tempfile.TemporaryDirectory(prefix="short-bounds-") as tmp:
        os.environ['LEAN_PATH'] = tmp + os.pathsep + os.environ['LEAN_PATH']
        subprocess.run(['lean', '--version'], check=True)
        subprocess.run(['lean', '-j', '4', '-o', str(Path(tmp)/'ShortBounds.olean'),
                        'ShortBounds.lean'], check=True)
        check()
        for tool in ['leanchecker', 'leanchecker-paranoid']:
            print(f"{tool} --fresh -v ShortBounds", flush=True)
            subprocess.run([str(prefix/'bin'/tool), '--fresh', '-v', 'ShortBounds'], check=True)
            print("OK", flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
