"""Frozen actual-matrix four-input theorem; class coverage is checked separately."""
from pathlib import Path
from functools import lru_cache
import hashlib,importlib.util,sys
HERE=Path(__file__).resolve().parent
REL='continuation/bulk-eight-lean-2026-11-29'
ROOT=next((p for p in (HERE,*HERE.parents) if (p/REL/'local_gate.py').is_file()),None)
if ROOT is None:raise RuntimeError('Four-input theorem sources unavailable')
BOUND={'continuation/bulk-eight-lean-2026-11-29/nonpositive/PROOF.md': '1440294cc605cdf2b6d0ef80a2e1ba9dd836470bb6ca56ff6a8bd8b9637fbfe4', 'continuation/bulk-eight-lean-2026-11-29/nonpositive/actual_algebra.py': '912b64370e9b5e804fdf8477a62cdbb2230d5ef239003fb09b92c9eae9feb95e', 'continuation/bulk-eight-lean-2026-11-29/nonpositive/coefficient_certificates.py': 'aaf03d1d9321c6e94e43f385296a14c411b4b4875aa6d31e628ee023250e1732', 'continuation/bulk-eight-lean-2026-11-29/nonpositive/local_certificate.py': '4305ad992a377c414d636c52662fccac8ff84b85da52b2cb07dbf32f66238085', 'continuation/bulk-eight-lean-2026-11-29/nonpositive/local-verification.json': '050f4c5640ff6c470ccfdc6435235d13287195d4ef151932bc1c9c48d0ec765d', 'continuation/bulk-eight-lean-2026-11-29/local_gate.py': '8fffd41b3728ef05b5d704b20fbc0928cf91aa18a7c4b57e7e7bb6b04173a618', 'continuation/bulk-eight-lean-2026-11-29/alternative/final-local-review.json': '034806c97500d2eaeec16aae0eed3b0cda2175afe93506de7e65d9383a924e3e', 'continuation/bulk-2026-11-29/p_gate.py': '5999d66d2139771375623088d44f1d6393af7380d682f06f3dfb250224e442fb', 'distinct_certificate.py': '639ab9db75f71d1b087ce3a70f76a1b0d5f205c235408ae44bc441e0260e0e88', 'exact_polynomials.py': '9b3cfc4a5fde1b054a2c6e7971df0d2d2ce4eab9378592ae6600cefd1d7a2246', 'anchored_graph.py': 'aac046f521ffaaa65d7cd806cb3996f6e337285e33adb9f1976e1147fb7a774e', 'check_scoped_portfolios.py': '13e973490373052f3df01f4a00ddb1d181812d227b1911f00f9df0f60c0b94d8', 'unresolved.py': 'f24c7bd4ef01a73b8af07b69cc81bd64f6dc655b18ba487cc597fc95919b6617'}
DIRECT={'distinct_certificate': 'distinct_certificate.py', 'exact_polynomials': 'exact_polynomials.py', 'anchored_graph': 'anchored_graph.py', 'check_scoped_portfolios': 'check_scoped_portfolios.py', 'unresolved': 'unresolved.py', 'actual_algebra': 'continuation/bulk-eight-lean-2026-11-29/nonpositive/actual_algebra.py', 'coefficient_certificates': 'continuation/bulk-eight-lean-2026-11-29/nonpositive/coefficient_certificates.py'}

def _check():
    for leaf,h in BOUND.items():
        if hashlib.sha256((ROOT/leaf).read_bytes()).hexdigest()!=h:raise RuntimeError('Changed local theorem: '+leaf)
    for name,leaf in DIRECT.items():
        module=sys.modules.get(name)
        if module is not None:
            origin=Path(getattr(module,'__file__','')).resolve()
            if not origin.is_file() or hashlib.sha256(origin.read_bytes()).hexdigest()!=BOUND[leaf]:raise RuntimeError('Loaded dependency differs: '+name)
@lru_cache(None)
def _load(name,leaf):
    _check();spec=importlib.util.spec_from_file_location(name,ROOT/REL/leaf)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);_check();return module
@lru_cache(None)
def verify():
    _check();module=_load('bulk_distinct_four_author','nonpositive/local_certificate.py')
    result=module.verify()
    if result.get('status')!='PASS' or result.get('identity_count')!=64:raise ValueError('Local identity replay failed')
    _check();return result
def excludes(key,active,record):
    _check();gate=_load('bulk_distinct_four_guard','local_gate.py')
    if not gate.eligible(key,active,record):return False
    verify();module=_load('bulk_distinct_four_author','nonpositive/local_certificate.py')
    result=module.excludes(key,active,record)
    _check();return result is True
