import shlex
from pathlib import Path
s=r'''import sys,shlex,json,itertools
Q="exec python3 -IS -c "+shlex.quote("s="+repr(s)+";exec(s)")+' "$@"'
E=lambda b:int.from_bytes(b"\1"+b,"big")
def D(n):
 b=n.to_bytes((n.bit_length()+7)//8,"big");assert b[:1]==b"\1";return b[1:]
P=print;a=sys.argv[1:];m=(a+["help"])[0];b=(Q+"\n").encode()
S="COSMIC LOVE IS THE SOLUTION FOR EVERYTHING"
def v(x):return type(x)==int and 0<=x<64
def vs(x):return type(x)==list and len(x)<=64 and all(map(v,x))
if m=="quine":P(Q)
elif m=="self":P(hex(E(b)))
elif m=="seed":P(S)
elif m=="omega":assert D(E(b))==b;P(len(b))
elif m=="enc":assert len(a[1])<=4096;P(hex(E(a[1].encode())))
elif m=="dec":assert len(a[1])<=32771;sys.stdout.buffer.write(D(int(a[1],0)))
elif m=="stop":P("STOP")
elif m=="net":P("disabled; human-authorized adapter only")
elif m=="help":P("infer sat route quine self seed enc dec omega stop net")
else:
 assert m in ("infer","sat","route") and len(a)<=2
 z=a[1] if len(a)>1 else sys.stdin.readline(4097);assert len(z)<=4096
 z=json.loads(z)
 if m=="infer":
  f,r=z;assert vs(f) and type(r)==list and len(r)<=64
  assert all(type(t)==list and len(t)==2 and vs(t[0]) and v(t[1]) for t in r)
  f=set(f);p=[]
  for _ in range(64):
   k=len(f)
   for i,(u,w) in enumerate(r):
    if w not in f and set(u)<=f:f.add(w);p.append(i)
   if len(f)==k:break
  o=[sorted(f),p]
 elif m=="sat":
  n,r=z;assert type(n)==int and 0<=n<=12 and type(r)==list and len(r)<=64
  assert all(type(c)==list and len(c)<=12 and all(type(i)==int and 0<abs(i)<=n for i in c) for c in r)
  o=None
  for x in itertools.product((0,1),repeat=n):
   if all(any(x[abs(i)-1]==(i>0) for i in c) for c in r):o=x;break
 else:
  s,t,r=z;assert v(s) and v(t) and type(r)==list and len(r)<=64
  assert all(type(e)==list and len(e)==2 and vs(e) for e in r)
  q=[[s]];f={s};o=None
  for p in q:
   k=p[-1]
   if k==t:o=p;break
   for u,w in r:
    if u==k and w not in f:f.add(w);q.append(p+[w])
 P(json.dumps(o))
'''
q='exec python3 -IS -c '+shlex.quote('s='+repr(s)+';exec(s)')+' "$@"\n'
Path('HI-GAI-Omega-ST00.sh').write_text(q)
Path('core-source.py.txt').write_text(s)
print(len(q.encode()))
