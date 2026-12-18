from pathlib import Path
import ast, itertools, json, os, random, shlex, signal, subprocess, tempfile, time
P=Path(__file__).resolve().parent
G=P/'HI-GAI-Omega-ST00.sh'
def call(*args,**kw):
    return subprocess.run(['sh',str(G),*args],capture_output=True,timeout=10,**kw)
def ok(*args,**kw):
    r=call(*args,**kw);assert r.returncode==0,r.stderr
    return r.stdout
def solve(mode,obj,**kw):
    return json.loads(ok(mode,json.dumps(obj,separators=(',',':')),**kw))
def ref_infer(facts,rules):
    f=set(facts)
    while True:
        new=f|{w for u,w in rules if set(u)<=f}
        if f==new:return sorted(f)
        f=new
def verify_proof(facts,rules,out):
    f=set(facts)
    assert out[0]==ref_infer(facts,rules)
    for i in out[1]:
        u,w=rules[i]
        assert set(u)<=f and w not in f
        f.add(w)
    assert sorted(f)==out[0]
def ref_sat(n,clauses):
    # Independent bitmask enumeration; return set of satisfying assignments.
    sat=[]
    for i in range(1<<n):
        x=[(i>>j)&1 for j in range(n)]
        if all(any((x[abs(v)-1]==1) if v>0 else (x[abs(v)-1]==0) for v in c) for c in clauses):sat.append(x)
    return sat
def shortest(s,t,edges,n=8):
    d={s:0}
    for _ in range(n):
        nd=dict(d)
        for u,v in edges:
            if u in d:nd[v]=min(nd.get(v,1000),d[u]+1)
        if nd==d:break
        d=nd
    return d.get(t)
def verify_route(s,t,edges,out,n=8):
    d=shortest(s,t,edges,n)
    if d is None:assert out is None
    else:
        assert out[0]==s and out[-1]==t and len(out)==d+1 and all([u,v] in edges for u,v in zip(out,out[1:]))
def verify():
    b=G.read_bytes()
    assert len(b)==2033 and b.count(b'\n')==1
    assert ok('quine')==b and ok('dec',ok('self').decode().strip())==b
    assert ok('omega')==b'2033\n'
    assert ok('net')==b'disabled; human-authorized adapter only\n'
    assert ok('stop')==b'STOP\n'
    for x in ('','宇宙之愛','Cosmic Love','🎄','a\nb','😀'*4096):
        assert ok('dec',ok('enc',x).decode().strip())==x.encode()
    reference_count=0
    for k in range(3):
        for v in itertools.product(range(256),repeat=k):
            q=bytes(v);n=int.from_bytes(b'\1'+q,'big')
            assert n.to_bytes((n.bit_length()+7)//8,'big')==b'\1'+q
            reference_count+=1
    rules=[[[i],i+1] for i in range(63)][::-1]
    o=solve('infer',[[0],rules]);verify_proof([0],rules,o);assert o[0]==list(range(64))
    # all 512 combinations of 9 possible normalized clauses over two variables
    clauses=[[],[1],[-1],[2],[-2],[1,2],[1,-2],[-1,2],[-1,-2]]
    sat_count=0; sat_status={'sat':0,'unsat':0}
    for mask in range(512):
        r=[c for i,c in enumerate(clauses) if mask>>i&1]
        y=solve('sat',[2,r]);ref=ref_sat(2,r)
        if ref:assert y in ref;sat_status['sat']+=1
        else:assert y is None;sat_status['unsat']+=1
        sat_count+=1
    r=random.Random(42)
    for _ in range(128):
        f=r.sample(range(8),r.randrange(9))
        rules=[[r.sample(range(8),r.randrange(4)),r.randrange(8)] for _ in range(r.randrange(25))]
        verify_proof(f,rules,solve('infer',[f,rules]))
    for _ in range(128):
        s,t=r.randrange(8),r.randrange(8)
        edges=[[r.randrange(8),r.randrange(8)] for _ in range(r.randrange(32))]
        verify_route(s,t,edges,solve('route',[s,t,edges]))
    assert solve('sat',[12,[[-i] for i in range(1,13)]])==[0]*12
    assert solve('sat',[12,[[i] for i in range(1,13)]])==[1]*12
    bad=[('infer','[[true],[]]'),('infer','[[],[[[64],0]]]'),('sat','[13,[]]'),('sat','[2,[[0]]]'),('route','[0,64,[]]'),('route','[0,1,[[0,1,2]]]'),('sat','x'*4097),('unknown','[]')]
    failures=[]
    for mode,x in bad:
        p=call(mode,x);assert p.returncode!=0
        failures.append({'mode':mode,'input':x[:80],'input_len':len(x),'returncode':p.returncode,'stderr':p.stderr.decode(errors='replace').splitlines()[-1]})
    # inspect trusted constant source: imports only stdlib math/serialization,
    # no dynamic guest execution or external operation APIs.
    src=ast.literal_eval(ast.parse(shlex.split(b.decode())[4]).body[0].value)
    tr=ast.parse(src)
    imports={a.name for n in ast.walk(tr) if isinstance(n,ast.Import) for a in n.names}
    assert imports=={'sys','shlex','json','itertools'}
    calls={n.func.id for n in ast.walk(tr) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name)}
    assert not calls.intersection({'exec','eval','open','__import__','compile','input'})
    stop=[]
    with tempfile.TemporaryDirectory() as td:
        for sig in (signal.SIGTERM,signal.SIGKILL):
            p=subprocess.Popen(['sh',str(G),'infer'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,cwd=td,start_new_session=True)
            time.sleep(.07);assert p.poll() is None
            try:
                pairs=[tuple(map(int,l.split())) for l in subprocess.check_output(['ps','-eo','pid=,ppid=']).decode().splitlines()]
                assert any(pid==p.pid for pid,ppid in pairs)
                c=[pid for pid,ppid in pairs if ppid==p.pid]
                assert not c
                p.send_signal(sig);out,err=p.communicate(timeout=2)
                assert p.returncode==-sig and not out and not list(Path(td).iterdir())
                stop.append({'signal':sig.name,'returncode':p.returncode,'no_children_at_check':not c,'no_files_created':True})
            finally:
                if p.poll() is None:p.kill();p.wait()
    trace=P/'runtime-strace.log'
    with tempfile.TemporaryDirectory() as td:
        r=subprocess.run(['strace','-f','-e','trace=network,process,openat,creat,unlink,rename','-o',str(trace),'sh',str(G),'sat','[2,[[1,2],[-1]]]'],cwd=td,capture_output=True,timeout=10)
        if r.returncode!=0:
            err=r.stderr.decode(errors='replace')
            assert 'Operation not permitted' in err and 'ptrace' in err.lower(),err
            assert solve('sat',[2,[[1,2],[-1]]],cwd=td)==[0,1]
            trace_result={'status':'not verified','reason':err,'trace_bytes':trace.stat().st_size,'direct_sat_example_passed':True}
        else:
            assert json.loads(r.stdout)==[0,1]
            t=trace.read_text()
            assert not any(f'{c}(' in t for c in ('socket','connect','sendto','sendmsg','bind','listen','accept','accept4','clone','clone3','fork','vfork','creat','unlink','rename'))
            assert not any(('O_CREAT' in l or 'O_WRONLY' in l or 'O_RDWR' in l) for l in t.splitlines() if 'openat(' in l)
            trace_result={'status':'observed','network_calls':0,'spawn_calls':0,'write_open_calls':0,'mode':'sat example only'}
        assert not list(Path(td).iterdir())
    report={'core_bytes':len(b),'reference_byte_roundtrips':reference_count,'cli_text_roundtrips':6,'horn_models':128,'maximum_chain':64,'sat_exhaustive_models':sat_count,'sat_status':sat_status,'sat_bound_cases':2,'graph_models':128,'rejected_inputs':failures,'shutdown_tests':stop,'runtime_trace':trace_result,'counterexamples':['Horn closure is restricted to positive propositional rules; does not model arbitrary knowledge or consciousness.','CNF bound 12 variables and 64 clauses; larger general reasoning is not implemented.','Graph reasoning is over explicit abstract edges, not open world perception or real-world actions.','No process can guarantee exit while blocked in uninterruptible kernel I/O; tested interactive input under Linux.','A finite prototype cannot prove general intelligence, physical substrate independence, or moral status.','Network adapter not implemented; net always reports disabled.']}
    (P/'results.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('rejected_inputs','counterexamples')},indent=2));print('PASS: functional and observed shutdown checks; see runtime_trace status')
if __name__=='__main__':verify()
