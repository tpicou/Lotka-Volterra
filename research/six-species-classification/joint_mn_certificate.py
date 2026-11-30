"""Exact jointly optional input theorem with strict labelled family dispatch."""
from pathlib import Path
from functools import lru_cache
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
KEY=(0x54a528630,0x540408400)
FAMILIES=((22,41,51,60),(22,23,41,51,60),(22,41,45,51,60),(22,23,41,45,51,60),(41,51,54,60),(22,51,57,60),(22,23,51,57,60))
@lru_cache(maxsize=1)
def verify():
 from check_scoped_portfolios import pattern_from_masks
 canonical=pattern_from_masks(*KEY).split('/')
 profile=['-0+0+0','0-0+-+','-0-000','--+-0-','-+00-0','000+0-'];p=(5,3,0,4,2,1)
 if any(profile[i][j]!=canonical[p[i]][p[j]] for i in range(6) for j in range(6)):raise ValueError('Joint matrix binding')
 profile=['--0-+-','+-0000','00--0+','00+-+0','000--0','++-00-'];p=(4,1,2,5,0,3)
 if any(profile[i][j]!=canonical[p[i]][p[j]] for i in range(6) for j in range(6)):raise ValueError('Shared root2 matrix binding')
 from mn_identities import verify as identities_verify
 from mn_source_gate import verify as source_verify
 from root2_shared import verify as root2_verify
 return dict(status='PASS',matrix_identities=identities_verify(),source_certificate=source_verify(),root2_identities=root2_verify())
def excludes(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v)is not int for v in key) or key!=KEY:return False
 if not isinstance(active,(tuple,list)) or any(type(v)is not int for v in active) or tuple(active) not in FAMILIES:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope)is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v)is not int or not 0<=v<1<<64 for z in [hi,lo] for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 if tuple(active) in ((22,51,57,60),(22,23,51,57,60)):
  high=((0,22),(3,51),(1,60),(2,57));low=((5,22),)
 elif 54 in active:
  high=((2,41),(1,60),(3,51),(0,54));low=((4,41),)
 else:
  high=((2,41),(1,60),(3,51),(0,22))+(((5,23),) if 23 in active else ());low=((4,41),(5,22))
 if any(not(hi[i]>>s&1) for i,s in high):return False
 if any(not(lo[i]>>s&1) for i,s in low):return False
 verify();return True
if __name__=='__main__':
 result=verify();(HERE/'joint-mn-certificate.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':result['status'],'matrix_identities':result['matrix_identities']['exact_identities'],'new_coefficients':result['source_certificate']['new_positive_coefficients'],'base_coefficients':result['source_certificate']['base']['positive_coefficients']}))
