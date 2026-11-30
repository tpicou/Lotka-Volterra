from pathlib import Path
from functools import lru_cache
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent;PUBLIC=Path(__file__).resolve().parent;sys.path.insert(0,str(PUBLIC))
from mn_source import components,increment
from mn_packed import variables,decode,self_check
EXPECTED={1:(561156,'caffbabdd8a8e42ed4da912a46251a48e16c6963ad7fcb15172c084def625301',265380),2:(89047,'e2918f78f4454096a5fa2e641abfbc2ce6cb86768e1044d68886ac81c848933d',45488)}
@lru_cache(maxsize=1)
def verify():
 checks=self_check();rows=[]
 for degree in (1,2):
  started=time.monotonic();poly=increment(components(variables()),degree);count,expected,nfree=EXPECTED[degree]
  if len(poly.terms)!=count or any(c<=0 for c in poly.terms.values()):raise ValueError('Positive exact coefficient count')
  digest=hashlib.sha256();digest.update(b'[');free=0
  for idx,mon in enumerate(sorted(poly.terms)):
   exponents=decode(mon);free+=exponents[-1]==0
   if idx:digest.update(b',')
   digest.update(('['+json.dumps(exponents,separators=(',',':'))+','+str(poly.terms[mon])+']').encode())
  digest.update(b']')
  if digest.hexdigest()!=expected or free!=nfree or not free:raise ValueError('Coefficient hash or weak boundary')
  rows.append(dict(degree=degree,positive_coefficients=count,sha256=expected,n_free_terms=free,seconds=round(time.monotonic()-started,3)))
 from gain_nested_endpoint import verify as base_verify
 base=base_verify()
 return dict(status='PASS',self_checks=checks,new_positive_coefficients=sum(r['positive_coefficients'] for r in rows),polynomials=rows,base=base)
if __name__=='__main__':
 result=verify();(HERE/'source-gate.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
