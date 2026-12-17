"""Offline proof input packaging. Python 3.12, no network or checkout writes."""
import csv, hashlib, sys, zipfile, io
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
manifest=Path(__file__).with_name('payload.tsv')
def sha(b):return hashlib.sha256(b).hexdigest()
def paths():
    rows=list(csv.DictReader(manifest.read_text('utf8').splitlines(),delimiter='\t'))
    assert len(rows)==len(set(r['path']for r in rows))==7181
    for r in rows:
        name=r['path']
        assert name and not any(c in name for c in ':\\') and all(t not in ('','.','..')for t in name.split('/'))
        if r['kind']=='input':assert name.startswith('research/')
    return {r['path']:r for r in rows}
def content(root,r):
    p=(root/r['path']).resolve()
    assert p.is_relative_to(root)
    b=p.read_bytes()
    assert len(b)==int(r['bytes']) and sha(b)==r['sha256'],p
    return b
def pack(root,out):
    out.mkdir(exist_ok=False,parents=True)
    no=0
    z=None
    for name,r in paths().items():
        b=content(root,r)
        if r['kind']!='input' or r['public_action']!='add':continue
        if z is None or buf.tell()+len(b)>40*2**20:
            if z:z.close()
            no+=1
            buf=out/f'six-inputs-{no:02}.zip'
            z=zipfile.ZipFile(buf,'x')
            buf=z.fp
        z.writestr(zipfile.ZipInfo(name),b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
    z.close()
    audit(out)
def audit(out):
    want={k:r for k,r in paths().items() if r['kind']=='input' and r['public_action']=='add'}
    assert len(want)==4201
    total=0
    for file in sorted(out.glob('*.zip')):
        size=file.stat().st_size
        assert size<42*2**20
        total+=size
        print(file.name,size,sha(file.read_bytes()))
        with zipfile.ZipFile(file) as z:
            for entry in z.infolist():
                r=want.pop(entry.filename)
                assert entry.file_size==int(r['bytes']) and sha(z.read(entry))==r['sha256']
    assert not want
    print('Verified 4201 files, compressed bytes',total)
if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='audit':audit(Path(sys.argv[2]))
    elif len(sys.argv)==4 and sys.argv[1]=='pack':pack(Path(sys.argv[2]).resolve(),Path(sys.argv[3]))
    else:raise SystemExit('pack INSTALLED_PROJECT NEW_DIRECTORY | audit DIRECTORY')
