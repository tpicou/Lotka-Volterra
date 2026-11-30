"""Independent final proof/gate scope review for the unified distinct theorem."""
from pathlib import Path
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;PRIMARY=HERE.parent/'nonpositive'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('review_unified_distinct',PRIMARY/'local_certificate.py')
cert=importlib.util.module_from_spec(spec);spec.loader.exec_module(cert)
result=cert.verify();assert result['identity_count']==64 and result['positive_coefficient_count']==255577
accepted=rejected=0
for key,binding in cert.bindings().items():
    for shape in ('51','50','5051'):
        active=binding['active'+shape];gain=binding['high51' if shape=='51' else 'high50']
        scope=sum(1<<s for s in active);hi=[0]*6;lo=[0]*6
        for s in active:
            for i in range(6):
                if s>>i&1:hi[i]|=1<<(s^(1<<i))
        for s,i in gain:hi[i]|=1<<s
        assert cert.excludes(key,active,(scope,hi,lo));accepted+=1
        bad=[]
        for s,i in gain:
            lost=hi.copy();lost[i]&=~(1<<s);bad.append((key,active,(scope,lost,lo)))
        for s in active:
            for i in range(6):
                if s>>i&1:
                    lost=hi.copy();lost[i]&=~(1<<(s^(1<<i)));bad.append((key,active,(scope,lost,lo)))
        bad += [(key,active,(0,hi,lo)),(key,active[::-1],(scope,hi,lo)),
            (key,active+(active[-1],),(scope,hi,lo)),((True,key[1]),active,(scope,hi,lo)),
            (key,active,(scope,hi[:5],lo)),(key,active,(scope,hi,hi))]
        for args in bad:
            assert not cert.excludes(*args);rejected+=1
        # The five-face F theorem accepts either external F0 sign and no sign.
        if shape=='50':
            perm=binding['permutation'];face=sum(1<<perm[i] for i in range(6) if 50>>i&1);row=perm[0]
            for is_high in (False,True):
                h=hi.copy();l=lo.copy();(h if is_high else l)[row]|=1<<face
                assert cert.excludes(key,active,(scope,h,l));accepted+=1
report=dict(status='PASS',scope=__doc__,accepted=accepted,rejected=rejected,
    mathematical_findings=[
        'E51 direct gap uses e(1+b)>e+b since e>1,b>0 and therefore follows from H50.',
        'Physical selected E51 forces F0=P*x0(E)>0; E2 is then positive from the F2 guard.',
        'Six-face deletion handles F3<=0 including zero; replacement uses E3>F3>0 and decreases row2.',
        'Exact three-shape guards require all selected physical bits and seven gains, with no F0 sign guard.',
        'All sixteen canonical optional-input bindings are finite and distinct.'],
    source_sha256={str(p):sha(p) for p in [PRIMARY/'PROOF.md',PRIMARY/'actual_algebra.py',
        PRIMARY/'coefficient_certificates.py',PRIMARY/'local_certificate.py',PRIMARY/'local-verification.json',
        HERE/'H50-MATHEMATICAL-REVIEW.md',HERE/'SOURCE-REDUCTION.md',HERE/'h50-coefficients-independent.json',
        HERE/'source-identities.json',Path(__file__)]},
    limitation='This is a local mathematical and gate review; complete class replay and Lean proof are separate.')
(HERE/'final-local-review.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(dict(status='PASS',accepted=accepted,rejected=rejected)))
