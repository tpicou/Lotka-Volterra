"""Hash-checked loader for a frozen local theorem; class coverage is separate."""
from pathlib import Path
import hashlib, importlib.util, sys
HERE=Path(__file__).resolve().parent
PRIVATE_REL='continuation/profile-a-uvw-2026-11-28/coverage'
SOURCE='optional_source35.py'
BOUND={'../lotka-volterra/verify.py': 'b5f7ff88f7ea5993ca812bba499b9470a1dfe090185fe31a152e77626d9ba622',
 'anchored_graph.py': 'aac046f521ffaaa65d7cd806cb3996f6e337285e33adb9f1976e1147fb7a774e',
 'check_invasion.py': 'c042f807a2755476c8e207246f6df0a2e97fbf616c020c88423920b667ea2436',
 'check_portfolio_paths.py': '3bf09dd64b412c161ceca627da10052284a31907c69dad1ccb736c86aaf23888',
 'check_scoped_portfolios.py': '13e973490373052f3df01f4a00ddb1d181812d227b1911f00f9df0f60c0b94d8',
 'classify.py': 'f0ad7ad6d4e0bdc2db5b4d02946af3e7264bdcfca5d680fe1d2cc1d3bfea81c1',
 'clone_quotient.py': 'd641a834beb054f7bd9e05ac8e6b10dd7b46c1c50cd8c3395fd0d93837fe69e9',
 'conditional_rate_minors.py': '539f87240b2a2e6e4fe988b0a239400c71c07fc229dbd8f83a592e69837e1cb7',
 'continuation/profile-a-uvw-2026-11-28/algebra/source35/PROOF.md': 'e2be2aa848f0ba61fcfc90178cf4e959ba33f3c4f0bbd67c91ee13401a9df46c',
 'continuation/profile-a-uvw-2026-11-28/algebra/source35/verification.json': 'd5205836b22707f0e5bcd429c6d82565616f13f3b2abdf8e896d3530f2e53753',
 'continuation/profile-a-uvw-2026-11-28/algebra/source35/verify.py': '5c4814d8fd29cdb0df8a2976c7484436a5ae1b51b917ad0b1d506b5f14796c32',
 'continuation/profile-a-uvw-2026-11-28/coverage/optional_certificate_common.py': '6e0123ae293368ba872a02df40092aebe6d63a3f851850794db260dc8463e213',
 'continuation/profile-a-uvw-2026-11-28/coverage/optional_source35.py': '919f7e1065a682a02516f1c6c23d1656978df08d21c6fc712c2084c9e6470ec3',
 'continuation/profile-a-uvw-2026-11-28/coverage/runtime-lock.json': '99526ed86cc978841df0436b0294227d07af3bd04160dfea33dcb840f34d4567',
 'continuation/profile-a-uvw-2026-11-28/reviews/generic-optional-independent-review.json': '2e94b59b0f5b7891e5cd323c4ab87e0e55c7c8570f271cb50c6f35394e08e2f7',
 'continuation/profile-a-uvw-2026-11-28/reviews/review_generic_optional.py': 'c2d162b6eb43ecc8d7c0126d36570165b8cbd3806824b42126db8b26812e2e92',
 'continuation/profile-a-uvw-2026-11-28/reviews/review_source35.py': '3ef3f5740c78bdf816c03c2dfa640ec0767e191a194051ac71a37a8d67634441',
 'continuation/profile-a-uvw-2026-11-28/reviews/source35-independent-review.json': 'e06052480fd40d5f5efeeb3497d05a3262d8e040b8c4de0c54589ab3b42a64ef',
 'continuation/profile-a-w-2026-11-28/algebra/general-optional/PROOF.md': '20873aa10784a8c8539836e65a3913a0039042b0e63f54a479cdeae7ecec2271',
 'continuation/profile-a-w-2026-11-28/algebra/general-optional/verification.json': '4698cbd02fde4fb05fc7a0034405ee48959f791f5ffc1dad85e7c8ba678950fc',
 'continuation/profile-a-w-2026-11-28/algebra/general-optional/verify.py': '8ea754e7ca4aee2c9a76ab31a6d8c11e083dedea2368b87a327405459e2f0c1d',
 'flower_decision.py': '3da65f48ef0d4afc7f90d499ce17bab9747b490c7a10b926ffb7b80f654f124a',
 'gain_lift.py': '511fe618193ea335a49966056a386aaa508562db07198d485e7fd2fdc4385053',
 'growth_comparisons.py': '368d5403ca1a48e3658d13b4e20abf4959748e69cc7d574e8a158e4702573226',
 'growth_elimination.py': 'da11df2082825d55a495f0687a43dc788edd155902a60634a7dae72b569dff33',
 'invasion_hybrid.py': '32ddb56d58bd00b8f9c44708d1491abb421b318fde90dba40bb04a1c857e2b85',
 'invasion_pivots.py': '4bb0be6ab1c8e1b5b81c0ccaaa53bf017356ae5c29b10774721550ebdd2cb5df',
 'invasion_query.py': 'db734d012326428482f4f61b2c2089984533fda3edc7519b48757cd6b60c2fa8',
 'invasion_ratio_wedges.py': '9b0582e75b9e68bb253f184361eeea4966199db0d952264f90afe9d573fdb44a',
 'invasion_ratios.py': '632973613db8193165af0f8ff646548d87b1aad722fb86996b58603517c744b5',
 'invasion_schur.py': '584be21d75e762b63fbd3909e4891432ef3e7b933aed7231aa82a13e1c352ee6',
 'invasion_signs.py': '459b25921f6ee5f2edf87134d7354de9dcae12fb93a8b7bae13c7b377ef5ce88',
 'itinerary_minors.py': '6fe74fba5075baa251e3426c2c17c03cc780725f6628524109ec26673221bedc',
 'itinerary_pivots.py': 'c5ad86a2bd273c26630e70ec720553433a4712387f0f053909c2d72258f8f744',
 'itinerary_query.py': '56b59f052eae8fe67a5b8709d51c8ff09e9cff4ad1c2e893208a10863988175f',
 'itinerary_sign_cuts.py': '02569890b200c343e58e35f4f6f64572b2df274d277254feee4b624b18db2bb4',
 'mixture_elimination.py': '9f8cdcadcf39ed21bd423c38edf7ef58733487b5cbfc80a3b9f7e0ef96ae802b',
 'portfolio_minors.py': '2975357dc9ff370f8b3eb0ba0a9177ec94d8f86c2eecebc94201257e106f0d74',
 'portfolio_repulsion.py': 'ddd49e1733a589f8c36616421ddce7475ff42353e1e29e37e00ee572f89e5562',
 'principal_signs.py': '313358226d2aafe6df1392b228d72d66dee713dc31e9c7582cf81673d42c8164',
 'reciprocal_rule.py': 'd875a0970c19f4c25f6548111828f4f1a20f812f4f8ff33d4a7db26035bdcb59',
 'row_dual.py': 'fd46bbcdf4ee7b06cd942c584e4a209e7492550b8f20aa53a7c4febf93099e6b',
 'triangle_minors.py': 'c7b6ebca252e5f5d27a2dc48ea2cf551afaceb5b5321e4ef51e51384a36e9fca',
 'witness_faces.py': '0db2014d30558b5b784e4e8b08ae5b51460634fbd49807b23c23275c1e8b6a42'}
PUBLIC_MODULES=('anchored_graph', 'check_invasion', 'check_portfolio_paths', 'check_scoped_portfolios', 'classify', 'clone_quotient', 'conditional_rate_minors', 'flower_decision', 'gain_lift', 'growth_comparisons', 'growth_elimination', 'invasion_hybrid', 'invasion_pivots', 'invasion_query', 'invasion_ratio_wedges', 'invasion_ratios', 'invasion_schur', 'invasion_signs', 'itinerary_minors', 'itinerary_pivots', 'itinerary_query', 'itinerary_sign_cuts', 'mixture_elimination', 'portfolio_minors', 'portfolio_repulsion', 'principal_signs', 'reciprocal_rule', 'row_dual', 'triangle_minors', 'witness_faces')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ROOT=next((p for p in (HERE,*HERE.parents) if (p/PRIVATE_REL/SOURCE).is_file()),None)
if ROOT is None:raise RuntimeError('Frozen local theorem not found')
for relative,expected in BOUND.items():
    if digest(ROOT/relative)!=expected:raise RuntimeError('Changed local theorem dependency: '+relative)
spec=importlib.util.spec_from_file_location('_lv_frozen_profile_a_uvw_source35',ROOT/PRIVATE_REL/SOURCE)
gate=importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
def _check():
    for relative,expected in BOUND.items():
        if digest(ROOT/relative)!=expected:raise RuntimeError('Changed local theorem dependency: '+relative)
    for name in PUBLIC_MODULES:
        module=sys.modules.get(name)
        if module is not None and getattr(module,'__file__',None):
            if digest(Path(module.__file__))!=BOUND[name+'.py']:raise RuntimeError('Changed loaded dependency: '+name)
def _call(name,*args,**kwargs):
    _check()
    result=getattr(gate,name)(*args,**kwargs)
    _check()
    return result
def excludes(*args,**kwargs):return _call('excludes',*args,**kwargs)
def verify(*args,**kwargs):return _call('verify',*args,**kwargs)
if hasattr(gate,'eligible'):
    def eligible(*args,**kwargs):return _call('eligible',*args,**kwargs)
if hasattr(gate,'bindings'):
    def bindings(*args,**kwargs):return _call('bindings',*args,**kwargs)
_check()
