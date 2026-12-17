"""Check package integrity and source inventory. Use replay.py to compile and replay."""
import hashlib, re
from pathlib import Path
if not __debug__: raise SystemExit("Assertions required")
root=Path(__file__).resolve().parent
def read(p):
    return p.read_bytes().replace(b'\r\n',b'\n')
def hashfile(p):
    return hashlib.sha256(read(p)).hexdigest()
files={}
for line in (root/'SHA256SUMS').read_text(encoding="utf-8").splitlines():
    sha,name=line.split('  ')
    assert name not in files and Path(name).name==name
    assert hashfile(root/name)==sha,name
    files[name]=sha
extras = {p.name for p in root.iterdir()} - set(files) - {'SHA256SUMS', '.lake'}
assert not extras, sorted(extras)
src={p.name:read(p).decode('utf-8-sig') for p in root.glob('*.lean')}
assert len(src)==283
assert set(src)=={f for f in files if f.endswith('.lean')}
for name,s in src.items():
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern)\b|#eval',s),name
    for m in re.findall(r'^import (\S+)',s,re.M):
        assert m.split('.')[0] in ['Mathlib','Std','Lean','Init'] or m+'.lean' in src,(name,m)
assert sum(s.count('#print axioms') for s in src.values())==743
print('PASS',len(files),'hashes,',len(src),'sources, 743 axiom queries. Run replay.py separately.')
