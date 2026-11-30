"""Exhaust frozen optional-family roots without using any new analytic gate.

FastRules decisions are recomputed from unchanged authenticated sources. Every
survivor is classified against a written theorem's exact support-family scope;
that classification is not an approved gate, replay, or class verdict.
"""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import csv,hashlib,json,sys,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;PUBLIC=HERE.parents[2]
PRIOR=HERE.parents[1]/'profile-a-family-2026-11-28/coverage'
BASIS=HERE.parents[1]/'profile-a-w-2026-11-28/algebra/general-optional'
sys.path.insert(0,str(PUBLIC))
from anchored_graph import canonical_masks
from check_ordered_mixtures import FastRules
from check_endpoint_growth import containing_component,candidate_edges,has_spanning_cycle
from check_scoped_portfolios import pattern_from_masks
from row_dual import parse_scope_field
CASES={5:'3639b0520:140900500',6:'663d12160:440c12000',7:'5698f2620:440030600'}
POOL={tuple(sorted((*ss,27,57,*tt))) for n in range(1,4) for ss in combinations((7,15,23),n)
      for m in range(1,4) for tt in combinations((44,45,46),m)}
PAIR={tuple(sorted((23,27,39,57,*tt))) for m in range(1,4) for tt in combinations((44,45,46),m)}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text(encoding='utf-8'))
def need(ok,why):
    if not ok:raise ValueError(why)
def write(p,data):p.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8',newline='\n')
def run(optional,keytext):
    start=time.monotonic();out=HERE/(keytext.replace(':','-')+'.json')
    need(not out.exists(),'Preserve any prior audit before repeating')
    report=dict(status='RUNNING',key=keytext,scope=__doc__,class_verdict=None,analytic_gates_used=False,solver_runs=0,scanner_rerun=False)
    write(out,report)
    try:
        bootstrap=read(PRIOR/'bootstrap.json');need(bootstrap['status']=='PASS','Prior scanner incomplete')
        case=next(c for c in bootstrap['cases'] if c['key']==keytext)
        need(case['status']=='SCANNED' and case['exit_code']==0 and not case['excluded'],'Scanner case incomplete')
        tag=keytext.replace(':','-');raw=PRIOR/'fresh'/(tag+'.tsv');ctxpath=PRIOR/'contexts'/(tag+'.json')
        need(sha(raw)==case['stdout_sha256'] and sha(ctxpath)==case['context_sha256'],'Frozen scanner/context changed')
        need(sha(PRIOR/'fresh'/(tag+'.stderr.log'))==case['stderr_sha256'],'Frozen scanner diagnostic changed')
        scan=bootstrap['scanner']
        for p,h in {**scan['source_sha256'],**scan['copied_sources_sha256']}.items():need(sha(p)==h,'Scanner source changed')
        compiler=Path(scan['command'][0]);exe=PRIOR/'scanner/AnchorScopes.exe'
        need(sha(compiler)==scan['compiler_sha256'] and sha(exe)==scan['executable_sha256'],'Scanner compiler/executable changed')
        baseline=read(PRIOR/'baseline-hashes.json');need(sha(PRIOR/'baseline-hashes.json')==bootstrap['baseline_sha256'],'Historical scientific source map changed')
        literal=[list(r) for r in ('-+00-+','--+000','00--0+','00+-+0','+000-0','-00-0-')]
        for bit,i,j,sign in ((1,0,2,'+'),(2,1,5,'+'),(4,5,4,'-')):
            if optional&bit:literal[i][j]=sign
        literal=[''.join(r) for r in literal];key=tuple(int(x,16) for x in keytext.split(':'))
        need(canonical_masks(literal)==key,'Literal matrix canonical key differs')
        pattern=pattern_from_masks(*key);target=pattern.split('/')
        matches=[p for p in permutations(range(6)) if all(literal[i][j]==target[p[i]][p[j]] for i in range(6) for j in range(6))]
        need(len(matches)==1,'Nonunique literal permutation')
        perm=matches[0];inv={p:i for i,p in enumerate(perm)}
        def displayed(s):return sum(1<<inv[i] for i in range(6) if s>>i&1)
        def canonical(s):return sum(1<<perm[i] for i in range(6) if s>>i&1)
        ctx=read(ctxpath)
        need(ctx['key']==keytext and ctx['pattern']==pattern and ctx['binding']['profile_to_canonical']==list(perm),'Historical literal binding differs')
        rows=list(csv.DictReader(raw.read_text().splitlines(),delimiter='\t'))
        need(len(rows)==1 and rows[0]['support_hex']+':'+rows[0]['negative_hex']==keytext,'Wrong raw scanner row')
        field=rows[0]['cycle_support_masks'];raw_roots=list(parse_scope_field(field))
        need(raw_roots and len(raw_roots)==len(set(raw_roots))==case['raw_roots']==ctx['raw_roots'],'Duplicate/missing raw roots')
        need(hashlib.sha256(field.encode()).hexdigest()==ctx['field_sha256'],'Scanner field differs')
        regenerated=','.join(f'{scope:x}:'+ '+'.join(f'{v:x}' for v in hi)+':'+ '+'.join(f'{v:x}' for v in lo) for scope,hi,lo in raw_roots)
        need(regenerated==field,'Noncanonical scanner field')
        basis=read(BASIS/'verification.json')
        need(basis['status']=='PASS' and basis['exact_identities']==225 and {tuple(x) for x in basis['displayed_families']}==POOL|PAIR,'Frozen written theorem scope differs')
        need(len(POOL)==49 and len(PAIR)==7 and not POOL&PAIR,'Wrong support-family inventory')
        for p,h in basis['source_sha256'].items():need(sha(p)==h,'Frozen optional algebra source changed')
        fast=FastRules(pattern);roots={}
        for i,(scope,hi,lo) in enumerate(raw_roots):
            need(0<scope<2**63 and scope&1==0 and all(0<=v<2**64 for v in (*hi,*lo)),'Invalid raw root')
            signs=fast.signs.propagate(hi,lo);need(signs is not None,'Unexpected contradictory root')
            roots[i]=(scope,*map(tuple,signs))
            need(json.loads(json.dumps(roots[i]))==ctx['roots'][str(i)]['record'],'Propagated root differs from frozen context')
        counts=Counter();recorded=[];survivors=[];residuals=[]
        for index,root in roots.items():
            vertices=tuple(containing_component(root,roots.values()))
            need(list(vertices)==ctx['roots'][str(index)]['component'],'Compatible-cycle union differs')
            need(has_spanning_cycle(root[0],candidate_edges(*root)),'Root has no compatible spanning cycle')
            raw_vertices=tuple(s for s in range(64) if root[0]>>s&1)
            need(all(root[1][i]>>(s^(1<<i))&1 for s in raw_vertices for i in range(6) if s>>i&1),'Root physical resident guard missing')
            selections=[];local=Counter()
            for n in range(1,len(vertices)+1):
                for active in combinations(vertices,n):
                    ds=tuple(sorted(map(displayed,active)));fast_result=fast.excludes(active,root)
                    kind='existing-fast' if fast_result else 'written-source-pool-scope' if ds in POOL else 'written-source39-scope' if ds in PAIR else 'outside-written-scope'
                    item=dict(canonical=list(active),displayed=list(ds),existing_fast_excludes=fast_result,classification=kind)
                    if not fast_result:
                        selected=fast.active_record(active,root);need(selected is not None,'Fast false on contradictory physical selection')
                        need(all(selected[1][i]>>(s^(1<<i))&1 for s in active for i in range(6) if s>>i&1),'Selected physicality not inferred')
                        item['selected_record']=selected
                        survivor=dict(root=index,**item);survivors.append(survivor)
                        if kind=='outside-written-scope':residuals.append(survivor)
                    local[kind]+=1;counts[kind]+=1;selections.append(item)
            need(len(selections)==2**len(vertices)-1,'Subset enumeration incomplete')
            guards=[dict(face=displayed(s),species=inv[i],sign='positive' if root[1][i]>>s&1 else 'nonpositive')
                for s in raw_vertices for i in range(6) if not s>>i&1 and (root[1][i]|root[2][i])>>s&1]
            recorded.append(dict(index=index,record=root,canonical_component=list(vertices),displayed_component=sorted(map(displayed,vertices)),
                physical_root_faces=sorted(map(displayed,raw_vertices)),root_missing_growth_guards=guards,
                selections=selections,counts=dict(local),selected_subsets=len(selections)))
        bindings={}
        for name,module in list(sys.modules.items()):
            p=getattr(module,'__file__',None)
            if p:
                p=Path(p).resolve()
                if p.parent==PUBLIC:
                    need(str(p) in baseline and sha(p)==baseline[str(p)],'Actual loaded scientific source differs from frozen scanner baseline: '+str(p))
                    bindings[str(p)]=sha(p)
        for p in (Path(__file__),PRIOR/'bootstrap.json',PRIOR/'baseline-hashes.json',raw,ctxpath,PRIOR/'fresh'/(tag+'.stderr.log'),
            exe,compiler,PRIOR/'scanner/build.log',BASIS/'PROOF.md',BASIS/'verify.py',BASIS/'verification.json',*map(Path,scan['copied_sources_sha256'])):
            bindings[str(p.resolve())]=sha(p)
        for p,h in bindings.items():need(sha(p)==h,'Audit input changed during enumeration')
        report.update(status='PASS',optional_bits=optional,u=bool(optional&1),v=bool(optional&2),w=bool(optional&4),
            displayed_pattern='/'.join(literal),canonical_pattern=pattern,displayed_to_canonical=list(perm),
            canonical_to_displayed=[inv[i] for i in range(6)],all_face_mask_mapping={str(s):canonical(s) for s in range(64)},
            raw_roots=len(roots),roots=recorded,selected_subsets=sum(counts.values()),counts=dict(counts),
            surviving_selections=survivors,residual_selections=residuals,residual_count=len(residuals),
            theorem_scope_families=56,classification_only=True,
            approval_boundary='Membership in the written 56-family scope is recorded only. No generalized gate, independent theorem approval, final consumer replay, new baseline or class verdict is asserted.',
            source_sha256=bindings,seconds=round(time.monotonic()-start,3))
        write(out,report);print(json.dumps(dict(key=keytext,status='PASS',roots=len(roots),selections=sum(counts.values()),counts=dict(counts))),flush=True)
        return {k:report[k] for k in ('key','raw_roots','selected_subsets','counts','residual_count','displayed_to_canonical')}
    except BaseException as exc:
        report.update(status='FAIL',error_type=type(exc).__name__,error=str(exc));write(out,report);raise
if __name__=='__main__':
    results=[run(optional,key) for optional,key in CASES.items()]
    paths=[HERE/(key.replace(':','-')+'.json') for key in CASES.values()]
    write(HERE/'summary.json',dict(status='PASS',class_verdicts=None,analytic_gates_used=False,solver_runs=0,scanner_rerun=False,
        cases=results,total_roots=sum(x['raw_roots'] for x in results),selected_subsets=sum(x['selected_subsets'] for x in results),
        source_sha256={str(p):sha(p) for p in [Path(__file__),*paths]}))
