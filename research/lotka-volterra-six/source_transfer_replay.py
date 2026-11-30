"""Strict standard-library replay of all six reduced input increments."""
from pathlib import Path
from functools import lru_cache
import sys,time,json,hashlib
HERE=Path(__file__).resolve().parent
PUBLIC=Path(__file__).resolve().parent
sys.path.insert(0,str(PUBLIC))
from packed_endpoint import variables,decode,self_check
from source_transfer import components,increment,NAMES
EXPECTED={
 ('low',0):(65597,'9bfd35c311e9693f99b0f1645e6ebea30f59829035314c576fc62bb786528d49',27051),
 ('low',1):(675111,'d65bcd43f4d5de7646a22081272938431c724c1795bcb376bbd92e1dee41fd64',265380),
 ('low',2):(113447,'20a15396181b0e147ffe0bcb038457a786af74ada2973150e1fb34cda8016496',45488),
 ('high',0):(23113,'1dc116bea97059c18e34614b7c6ef28a031ffa8342d7babebcb305934c21910c',15455),
 ('high',1):(275391,'9eb71983b924caada63de762c5b0ee5ddbff61c80a55051bdf080d7e58246168',174020),
 ('high',2):(43688,'b03292c977f443107166fbd3810f40a6078b13c8e15ea1c7effc0735d5ce5bfa',28335)}
def require(v,msg):
 if not v:raise ValueError(msg)
@lru_cache(maxsize=1)
def verify():
 start=time.monotonic();self_checks=self_check();report=[]
 for regime in ('low','high'):
  z=components(variables(),regime)
  for degree in (0,1,2):
   t=time.monotonic();p=increment(z,degree);n,expected,kfree=EXPECTED[regime,degree]
   require(len(p.terms)==n,'term count')
   sha=hashlib.sha256();sha.update(b'[');free=0
   for idx,mon in enumerate(sorted(p.terms)):
    coef=p.terms[mon];require(type(coef) is int and coef>0,'positive exact integer coefficient')
    exponents=decode(mon);free+=exponents[-1]==0
    if idx:sha.update(b',')
    sha.update(('['+json.dumps(exponents,separators=(',',':'))+','+str(coef)+']').encode())
   sha.update(b']');require(sha.hexdigest()==expected,'coefficient SHA256');require(free==kfree and free>0,'strict kappa=0 boundary')
   row={'regime':regime,'degree':degree,'positive_coefficients':n,'sha256':expected,'kappa_free_terms':free,'seconds':round(time.monotonic()-t,3)}
   report.append(row);print(json.dumps(row),flush=True)
 return {'status':'PASS','self_checks':self_checks,'total_positive_coefficients':sum(r['positive_coefficients'] for r in report),'polynomials':report,'seconds':round(time.monotonic()-start,3),'scope':'new transfer increments only; prior four-core and nested endpoint base certificates are separate necessary dependencies'}
if __name__=='__main__':
 before={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in ('source_transfer.py','source_transfer_replay.py','packed_endpoint.py')}
 result=verify();after={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in before};require(before==after,'sources changed during replay')
 result['source_sha256']=before
 (HERE/'source-transfer-packed.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':result['status'],'total':result['total_positive_coefficients'],'seconds':result['seconds']}),flush=True)
