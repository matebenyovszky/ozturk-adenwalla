"""Direct test of the 13-row witness, independent of the block lemma.
For each deletion search for ANY minimal assignment on the other 12
using the translation test of deletion.py, without reducing to size 11.
"""
from deletion import translation
from math import lcm
if not __debug__: raise RuntimeError("Enable assertions")
rows={2:0,3:0,8:1,9:1,12:11,18:7,24:5,36:13,16:3,144:139,27:31,54:103,216:175}
D=tuple(sorted(rows))
N=lcm(*D)
assert N==432
private={}
for x in range(N):
    hits=[m for m in D if (x-rows[m])%m==0]
    assert hits,x
    if len(hits)==1: private.setdefault(hits[0],x)
assert set(private)==set(D)
print('period',N,'private points by modulus',sorted(private.items()),flush=True)
def retain(excluded):
    return translation(tuple(m for m in D if m not in excluded))
for m in D:
    assert not retain([m]),m
    print('excluded a MIN reassignment after deleting',m,flush=True)
assert retain([16,144])
assert retain([27,54,216])
print('PASS')

