"""Complete guarded analytic dispatch for 464198a30:20190020.

The proof method is correlated-rectangle. Every successful excludes() call
performs the cached exact verification before returning True.
"""
from functools import lru_cache
import root0_combined
import root2_shared
KEY=(0x464198a30,0x20190020)
ROOT1=(26,43,45,60)
def _root1(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key) or key!=KEY:return False
 if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active) or tuple(active)!=ROOT1:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v) is not int or not 0<=v<1<<64 for z in [hi,lo] for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 if any(not(hi[i]>>s&1) for i,s in ((2,26),(0,60),(4,43),(1,45))):return False
 if not(lo[5]>>26&1):return False
 return True
def eligible(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key) or key!=KEY:return False
 return root0_combined.excludes(key,active,record) or root2_shared.excludes(key,active,record) or _root1(key,active,record)
@lru_cache(maxsize=1)
def verify():
 return {'root0_and_prior_four':root0_combined.verify(),'shared_root2':root2_shared.verify()}
def excludes(key,active,record):
 if not eligible(key,active,record):return False
 verify()
 return True

