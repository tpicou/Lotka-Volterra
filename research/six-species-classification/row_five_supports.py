"""Strict applicability guards for the independently reviewed core exclusions."""
from functools import lru_cache
from pathlib import Path
import importlib.util
HERE=Path(__file__).resolve().parent
SPECS={
 (0x34e8b0220,0x304080020):('row_five_34.py',(0,1,4,2,3,5),(20,28,37,41,42)),
 (0x36c8b0220,0x304080020):('row_five_36.py',(0,1,4,2,3,5),(20,28,37,41,42)),
 (0x6a1918a10,0x601008a00):('row_five_6a.py',(1,0,2,3,4,5),(12,28,42,49,50)),
}
@lru_cache(None)
def load(key):
    path=HERE/SPECS[key][0]
    spec=importlib.util.spec_from_file_location('five_core_'+str(key[0]),path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    module.verify()
    return module
def excludes(key,active,record):
    if type(key) is not tuple or len(key)!=2 or any(type(x) is not int for x in key) or key not in SPECS:return False
    _,perm,target=SPECS[key]
    if not isinstance(active,(tuple,list)) or any(type(x) is not int for x in active) or tuple(active)!=target:return False
    if not isinstance(record,(tuple,list)) or len(record)!=3:return False
    scope,hi,lo=record
    if type(scope) is not int or not 0<=scope<2**64:return False
    if any(not isinstance(v,(tuple,list)) or len(v)!=6 for v in (hi,lo)):return False
    if any(type(x) is not int or not 0<=x<2**64 for v in (hi,lo) for x in v):return False
    if any(h&l for h,l in zip(hi,lo)):return False
    if any(not(scope>>s&1) for s in target):return False
    if any(not(hi[i]>>(s^(1<<i))&1) for s in target for i in range(6) if s>>i&1):return False
    def moved(s):return sum(1<<perm[i] for i in range(6) if s>>i&1)
    if any(not(hi[perm[i]]>>moved(s)&1) for i,s in ((0,50),(2,41),(3,49),(5,28))):return False
    if not(lo[perm[1]]>>moved(49)&1):return False
    load(key)
    return True
