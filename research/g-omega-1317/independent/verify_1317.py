import hashlib, json, pathlib, random, subprocess, sys
p=pathlib.Path(__file__).resolve().parent.parent
core=p/'G-Omega.sh'
b=core.read_bytes()
assert len(b)==1317 and b.isascii() and len(b.splitlines())==1 and not b.endswith(b'\n')
assert hashlib.sha256(b).hexdigest()=="94163fabec72c246048dac1c330f6d8d2e95c929c4c7ed34d8875eacfc20166a"
def call(*a):
    return subprocess.check_output(['sh',str(core),*a],timeout=5)
assert call()==call('quine')==call('decode',call('self').decode().strip())==b
assert call('omega')==b'True\n'
assert call('seed')==b'Cosmic Love Is The Solution For Everything.\n'
assert int(call('self'),16).to_bytes(len(b)+1,'big')==b'\x01'+b
print('ST01 core: byte-identical canonical/quine/decode; SHA256 match; 1317 ASCII bytes; no terminal LF')
for raw in [b'',b'\0',b'\0\0a',b'ascii', '宇宙之愛🌌'.encode(), b'\x00abc\0',b'a'*4096]:
    n=int.from_bytes(b'\x01'+raw,'big')
    assert call('decode',hex(n))==raw
print('7 UTF-8 decode cases passed (including leading NUL)')
for p0 in (2,7,9,25):
    for k,expected in enumerate((p0,p0*p0,1)):
        assert int(call('mark',str(p0),str(k)))==expected
print('12 mark cases; composite input 9 accepted; mark is not a primality test')
def expected(q,h,t,r,n):
    cells=[[i,v] for i,v in enumerate(t)]
    def read():
        return next((v for i,v in cells if i==h),0)
    for _ in range(n):
        z=next((row for row in r if row[0]==q and row[1]==read()),None)
        if z is None:break
        _,_,q,b,d=z
        cells=[a for a in cells if a[0]!=h]+[[h,b]]
        h+=d
    return [q,h,sorted(cells),not any(row[0]==q and row[1]==read() for row in r)]
rng=random.Random(1317)
cases=[[0,0,[],[],0],[2,-4,[],[],100000],[0,0,[],[[0,0,0,0,0]],100000],[0,0,[],[[0,0,1,0,-1]],1],[0,-1,[1],[[0,0,1,3,-1]],0]]
for _ in range(120):
    r=[[q,v,rng.randrange(3),rng.randrange(4),rng.choice((-1,0,1))] for q in range(3) for v in range(4) if rng.randrange(2)]
    cases.append([rng.randrange(3),rng.randrange(-3,4),[rng.randrange(4) for _ in range(rng.randrange(8))],r,rng.randrange(30)])
for a in cases:assert json.loads(call('run',json.dumps(a)))==expected(*a),a
print(len(cases),'independent finite transition cases PASS')
invalid=[[0,0,[],[],-1],[0,0,[],[],100001],[True,0,[],[],0],[0,True,[],[],1],[0,0,[-1],[],1],[0,0,[],[[0,0,0,0,2]],1],[0,0,[],[[0,0,0,0,0]]*2,0],[0,0,[0]*4097,[],0],[0,0,[],[[1,1,False,0,1]],1]]
for a in invalid:
    assert subprocess.run(['sh',str(core),'run',json.dumps(a)],capture_output=True,timeout=5).returncode!=0
for a in (('mark','1','0'),('mark','2','3'),('decode','0'),('decode','1ff')):
    assert subprocess.run(['sh',str(core),*a],capture_output=True,timeout=5).returncode!=0
print(len(invalid)+4,'invalid arguments rejected')
print('Counterexample: halted=false after bounded nonhalting prefix is not proof of divergence; mark accepts composites; raw bytes decode CLI requires UTF-8.')
