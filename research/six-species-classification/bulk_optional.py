"""Frozen optional-input local theorems; complete class coverage is checked separately."""
from pathlib import Path
from functools import lru_cache
import hashlib,importlib.util,sys
HERE=Path(__file__).resolve().parent
REL='continuation/bulk-2026-11-29'
ROOT=next((p for p in (HERE,*HERE.parents) if (p/REL/'local_gate.py').is_file()),None)
if ROOT is None:raise RuntimeError('Optional theorem sources unavailable')
BOUND={'continuation/bulk-2026-11-29/local_gate.py': 'd002b6454e69a21ef6e0c6b1d98387c412ba7e29e30f89623c8f9a31bff1f4f1', 'continuation/bulk-2026-11-29/distinct/PROOF.md': '6098462b9536764c2b32bcc0ddd9faadd6c5bbfed6dc09031780bedbf3bb3180', 'continuation/bulk-2026-11-29/distinct/local_certificate.py': 'f3c02106dea2c07b1c7532c6d1535a0361073764e0e8334d3bb15864d137813d', 'continuation/bulk-2026-11-29/distinct/independent-review.json': '4b566f5d8049989841d6e431111e8a421baaa412ee15e1784d0575b412ba5e9e', 'continuation/bulk-2026-11-29/averaged4e/PROOF.md': '9e0e60d81b81323c90c5a9e176ca92620756a70098d274862f1dbea97d8f78eb', 'continuation/bulk-2026-11-29/averaged4e/verify.py': 'fe699511067690603de30ed1c8d2efcab0194dadc65ce8d679e113d816625762', 'continuation/bulk-2026-11-29/host41/reviews/AVERAGED4E-INDEPENDENT-REVIEW.md': 'da3d093574988664a8cf6c1adff1c4399753b9e7b1380ef137409dd7f0e8d158', 'continuation/bulk-2026-11-29/host41/reviews/averaged4e-independent-symbolic.json': 'f7cdb2df3a80a6c3fa29da7a3cab364c142d00f8aa3f9bfcb32b1d801b4f9bdb', 'distinct_certificate.py': '639ab9db75f71d1b087ce3a70f76a1b0d5f205c235408ae44bc441e0260e0e88', 'exact_polynomials.py': '9b3cfc4a5fde1b054a2c6e7971df0d2d2ce4eab9378592ae6600cefd1d7a2246', 'anchored_graph.py': 'aac046f521ffaaa65d7cd806cb3996f6e337285e33adb9f1976e1147fb7a774e', 'check_scoped_portfolios.py': '13e973490373052f3df01f4a00ddb1d181812d227b1911f00f9df0f60c0b94d8', 'unresolved.py': 'f24c7bd4ef01a73b8af07b69cc81bd64f6dc655b18ba487cc597fc95919b6617'}
def _check():
    for leaf,h in BOUND.items():
        if hashlib.sha256((ROOT/leaf).read_bytes()).hexdigest()!=h:raise RuntimeError('Changed local theorem: '+leaf)
        if '/' not in leaf and leaf.endswith('.py'):
            module=sys.modules.get(leaf[:-3])
            if module is not None:
                origin=Path(getattr(module,'__file__','')).resolve()
                if not origin.is_file() or hashlib.sha256(origin.read_bytes()).hexdigest()!=h:raise RuntimeError('Loaded dependency differs: '+leaf)
@lru_cache(None)
def _load(name,leaf):
    _check();spec=importlib.util.spec_from_file_location(name,ROOT/REL/leaf)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);_check();return module
@lru_cache(None)
def verify(family):
    _check()
    module=_load('bulk_distinct_local','distinct/local_certificate.py') if family=='distinct' else _load('bulk_averaged_local','averaged4e/verify.py')
    result=module.verify()
    if result.get('status')!='PASS':raise ValueError('Local identity replay failed')
    _check();return result
def _excludes(family,key,active,record):
    _check();gate=_load('bulk_optional_guard','local_gate.py')
    if not gate.eligible(family,key,active,record):return False
    verify(family);_check();return True
def excludes_distinct(key,active,record):return _excludes('distinct',key,active,record)
def excludes_averaged4e(key,active,record):return _excludes('averaged4e',key,active,record)
