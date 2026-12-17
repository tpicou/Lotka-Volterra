"""Read-only test of a prepared public tree. Run with Python 3.12, assertions enabled."""
from pathlib import Path
import graphlib, re, sys
from package_inputs import paths,content
if not __debug__:raise RuntimeError('Assertions required')
target='Maths.SixSpeciesClassification.Hybrid.FinalAssembly'
def test(project):
    project=project.resolve()
    rows=paths()
    for r in rows.values():content(project,r)
    sys.path.insert(0,str(project/'scripts'))
    from check_sources import scrub,FORBIDDEN
    imports=re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\n]+)", re.M)
    deps={}
    ins=set()
    for file in [project/'Maths.lean',*sorted((project/'Maths').rglob('*.lean'))]:
        n='.'.join(file.relative_to(project).with_suffix('').parts)
        raw=file.read_text('utf-8-sig')
        code=scrub(raw)
        assert not FORBIDDEN.search(code),file
        deps[n]={m for clause in imports.findall(code)for m in clause.split()if m=='Maths' or m.startswith('Maths.')}
    order=list(graphlib.TopologicalSorter(deps).static_order())
    assert len(order)==len(deps)
    def closure(top):
        seen={top}
        for k in reversed(order):
            if k in seen:seen.update(deps[k])
        return seen
    assert not list((project/'vendor').rglob('*.lean'))
    old=closure('Maths')
    final=closure(target)
    assert final=={r['path'][:-5].replace('/','.')for r in rows.values()if r['kind']=='Lean'}
    for name in final:
        file=project/(name.replace('.','/')+'.lean')
        for s in re.findall(r'include_str\s+"([^"]+)"',file.read_text('utf-8-sig')):
            ins.add((file.parent/s).resolve().relative_to(project).as_posix())
    assert ins=={r['path']for r in rows.values() if r['kind']=='input'}
    assert set(deps)==old|final|{'Maths.Audit'}
    print('Reconciled',len(rows),'manifest entries,',len(final),'classification modules,',len(ins),'included files.')
    print('Default root',len(old),'extra modules for classification',len(final-old),'total including audit',len(deps))
    print('No source outside the two closures and the audit module.')
if __name__=='__main__':test(Path(sys.argv[1]))
