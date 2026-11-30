"""Strict rectangle-family dispatch with all source and endpoint dependencies replayed."""
from pathlib import Path
from functools import lru_cache
import sys
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
SPECS={
 (0x1c9528c10,0x180408010):(True,False),
 (0x589528c10,0x580408010):(False,True),
 (0x5c9528c10,0x580408010):(True,True),
}
P=(5,3,1,4,2,0) # displayed coordinate -> canonical coordinate
P2=(4,0,2,5,1,3) # shared-root2 displayed coordinate -> canonical coordinate
ROOT0=((21,42,51,60),(21,42,46,51,60),(21,23,42,51,60),(21,23,42,46,51,60))
ROOT1=((42,51,53,60),(42,46,51,53,60))
ROOT2=((21,51,58,60),(21,23,51,58,60))

def binding_audit():
 from check_scoped_portfolios import pattern_from_masks
 from anchored_graph import canonical_masks
 out=[]
 for key,(k,m) in SPECS.items():
  rows=['-0+0+0','0-0+-0','-0-000',('-' if m else '0')+'-+-0-','-+00-0',('+' if k else '0')+'00+0-']
  canonical=pattern_from_masks(*key).split('/')
  if any(rows[i][j]!=canonical[P[i]][P[j]] for i in range(6) for j in range(6)):
   raise ValueError('Literal profile permutation mismatch')
  if canonical_masks(rows)!=key:raise ValueError('Canonical key mismatch')
  rows2=['--0'+('-' if m else '0')+'+-','+-0'+('+' if k else '0')+'00','00--0+','00+-+0','000--0','+0-00-']
  if any(rows2[i][j]!=canonical[P2[i]][P2[j]] for i in range(6) for j in range(6)):
   raise ValueError('Shared-root2 literal profile mismatch')
  out.append({'key':f'{key[0]:x}:{key[1]:x}','k':k,'m':m,'profile_to_canonical':P,'root2_profile_to_canonical':P2})
 return out

def eligible(key,active,record):
 if not isinstance(key,tuple) or len(key)!=2 or any(type(v) is not int for v in key) or key not in SPECS:return False
 if not isinstance(active,(tuple,list)) or any(type(v) is not int for v in active):return False
 active=tuple(active)
 if active in ROOT0:
  high=((2,42),(0,60),(3,51),(1,21))+(((5,23),) if 23 in active else ())
  low=((4,42),(5,21))
 elif active in ROOT1:high=((2,42),(0,60),(3,51),(1,53));low=((4,42),)
 elif active in ROOT2:high=((1,21),(3,51),(0,60),(2,58));low=((5,21),)
 else:return False
 if not isinstance(record,(tuple,list)) or len(record)!=3:return False
 scope,hi,lo=record
 if type(scope) is not int or not 0<=scope<1<<64:return False
 if any(not isinstance(z,(tuple,list)) or len(z)!=6 for z in [hi,lo]):return False
 if any(type(v) is not int or not 0<=v<1<<64 for z in [hi,lo] for v in z):return False
 if any(a&b for a,b in zip(hi,lo)):return False
 if any(not(scope>>s&1) for s in active):return False
 if any(not(hi[i]>>(s^(1<<i))&1) for s in active for i in range(6) if s>>i&1):return False
 if any(not(hi[i]>>s&1) for i,s in high):return False
 if any(not(lo[i]>>s&1) for i,s in low):return False
 return True

@lru_cache(maxsize=1)
def verify():
 import current_four_certificate,nested_packed_replay,source_transfer_replay
 import rectangle_endpoint_identities,root2_shared
 return {'literal_bindings':binding_audit(),'base_four':current_four_certificate.verify(),
         'base_source':nested_packed_replay.verify(),'source_transfer':source_transfer_replay.verify(),
         'terminal_identities':rectangle_endpoint_identities.verify(),'shared_root2':root2_shared.verify()}

def excludes(key,active,record):
 if not eligible(key,active,record):return False
 verify()
 return True

if __name__=='__main__':print(binding_audit())
