"""Compare the labelled sets and successful single deletions of extension.py (referee) with the
output of Codex's deletion.py extend(first(), k, translation) dumped to codex_sets.json."""
import json
mine = json.load(open('extension_sets.json'))
cod = json.load(open('codex_sets.json'))['sets']
ok = True
for k in ('11', '12'):
    a, b = mine[k], cod[k]
    same_sets = set(a) == set(b)
    same_dels = same_sets and all(sorted(a[s]) == sorted(b[s]) for s in a)
    print(f'k={k}: referee {len(a)} sets, Codex {len(b)} sets; same labelled sets: {same_sets};'
          f' same successful deletions: {same_dels}')
    if not same_sets:
        print('  only referee:', sorted(set(a) - set(b)))
        print('  only Codex  :', sorted(set(b) - set(a)))
    ok &= same_sets and same_dels
    hist = {}
    for s, v in a.items():
        hist[len(v)] = hist.get(len(v), 0) + 1
    print(f'  histogram (#successful single deletions: #sets) {dict(sorted(hist.items()))}')
print('AGREE' if ok else 'DISAGREE')
