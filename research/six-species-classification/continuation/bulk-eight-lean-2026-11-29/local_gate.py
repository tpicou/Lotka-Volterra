"""Conditional discovery bindings; mathematical verification is a separate gate."""
from pathlib import Path
from functools import lru_cache
import importlib.util
HERE=Path(__file__).resolve().parent;PREVIOUS=HERE.parent/'bulk-2026-11-29'
spec=importlib.util.spec_from_file_location('previous_four_input_bindings',PREVIOUS/'p_gate.py')
previous=importlib.util.module_from_spec(spec);spec.loader.exec_module(previous)
SHARED=((26,0),(26,5),(28,0),(28,1),(37,3),(44,4))
SHAPES=((26,28,37,44,51),(26,28,37,44,50),(26,28,37,44,50,51))
@lru_cache(None)
def bindings():return previous.bindings('distinct')
def eligible(key,active,record):
    if type(key)is not tuple or len(key)!=2 or any(type(v)is not int for v in key) or key not in bindings():return False
    if type(active)not in (tuple,list) or any(type(s)is not int or not 1<=s<63 for s in active) or tuple(active)!=tuple(sorted(set(active))):return False
    if type(record)not in (tuple,list) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope)is not int or not 0<=scope<2**63:return False
    if any(type(a)not in (tuple,list) or len(a)!=6 for a in (hi,lo)):return False
    if any(type(v)is not int or not 0<=v<2**64 for a in (hi,lo) for v in a):return False
    if any(h&l for h,l in zip(hi,lo)) or any(not scope>>s&1 for s in active):return False
    if any(not hi[i]>>(s^(1<<i))&1 for s in active for i in range(6) if s>>i&1):return False
    perm=bindings()[key][0];inverse={v:i for i,v in enumerate(perm)}
    displayed=tuple(sorted(sum(1<<inverse[i] for i in range(6) if s>>i&1) for s in active))
    if displayed not in SHAPES:return False
    gains=SHARED+(((51,2),) if displayed==SHAPES[0] else ((50,2),))
    return all(hi[perm[i]]>>sum(1<<perm[j] for j in range(6) if s>>j&1)&1 for s,i in gains)
