import hashlib,pathlib,sys
root=pathlib.Path(__file__).resolve().parent
listed=set()
for row in (root/'SHA256SUMS').read_text().splitlines():
    digest,name=row.split('  ',1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:sys.exit('Changed file '+name)
    listed.add(name)
for suffix in ['.lean','.sh','.py']:
    for path in root.rglob('*'+suffix):
        if '.git' not in path.parts and path.relative_to(root).as_posix() not in listed:
            sys.exit('Unexpected source '+str(path))
print('Hashes matched for',len(listed),'files')
