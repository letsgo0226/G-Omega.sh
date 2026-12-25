"""G seed interface, bounded signed-tape checkpoint adapter. No external effects."""
import dataclasses as dc,hashlib,json,pathlib,subprocess
CORE=pathlib.Path(__file__).resolve().parents[1]/"g-omega-1317/G-Omega.sh"
CORE_SHA="94163fabec72c246048dac1c330f6d8d2e95c929c4c7ed34d8875eacfc20166a"
BLOB="592fe64bd5be2d785df035249272f3e1dc52dad5"
MAX_TOTAL=100000;MAX_CHUNK=128;MAX_TAPE=4096;MAX_ARG=120000;MAX_VALUE=2**31-1;MAX_COORD=10**9
class Rejected(ValueError):pass
def need(b,m):
    if not b:raise Rejected(m)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=True,allow_nan=False).encode()
def digest(x):return hashlib.sha256(canonical(x)).hexdigest()
def verify_core():
    b=CORE.read_bytes()
    need(len(b)==1317 and b.isascii() and hashlib.sha256(b).hexdigest()==CORE_SHA and hashlib.sha1(b"blob 1317\0"+b).hexdigest()==BLOB,"immutable core mismatch")
    return b
def invoke(args):
    verify_core()
    need(type(args)==list and 1<=len(args)<=4 and args[0] in ("quine","self","decode","omega","seed","mark","run"),"unsupported core entry")
    need(all(type(a)==str and len(a.encode())<=MAX_ARG for a in args),"argument limit")
    return subprocess.check_output(["sh",str(CORE),*args],timeout=5,stderr=subprocess.PIPE)
def bounded_int(v,l,h):return type(v)==int and l<=v<=h
def valid_rules(rules):
    need(type(rules)==list and len(rules)<=4096,"rules bound")
    need(all(type(z)==list and len(z)==5 and all(bounded_int(x,0,MAX_VALUE) for x in z[:4]) and type(z[4])==int and z[4] in (-1,0,1) for z in rules),"invalid rule")
    need(len({(a,b) for a,b,*_ in rules})==len(rules),"duplicate rule")
    return {(a,b):(c,d,e) for a,b,c,d,e in rules}
@dc.dataclass(frozen=True)
class State:
    q:int
    h:int
    cells:tuple # canonical observable tape: sorted nonzero cells only
    remaining:int
    rules_digest:str
    stopped:bool=False
    halted:bool=False
def validate(s,rules):
    need(isinstance(s,State) and bounded_int(s.q,0,MAX_VALUE) and bounded_int(s.h,-MAX_COORD,MAX_COORD),"state")
    need(type(s.cells)==tuple and len(s.cells)<=MAX_TAPE+MAX_CHUNK and all(type(x)==tuple and len(x)==2 and bounded_int(x[0],-MAX_COORD,MAX_COORD) and bounded_int(x[1],1,MAX_VALUE) for x in s.cells),"canonical cells")
    need(s.cells==tuple(sorted(s.cells)) and len({x[0] for x in s.cells})==len(s.cells),"cell order/uniqueness")
    need(bounded_int(s.remaining,0,MAX_TOTAL) and type(s.stopped)==type(s.halted)==bool and s.rules_digest==digest(rules),"state budget or rule identity")
    T=valid_rules(rules);need(s.halted==((s.q,dict(s.cells).get(s.h,0)) not in T),"halt flag")
    return s
def initial(q,h,t,rules,total=MAX_TOTAL):
    T=valid_rules(rules)
    need(type(t)==list and len(t)<=MAX_TAPE and all(bounded_int(x,0,MAX_VALUE) for x in t),"dense tape bound")
    need(bounded_int(q,0,MAX_VALUE) and bounded_int(h,-MAX_COORD,MAX_COORD) and bounded_int(total,0,MAX_TOTAL),"initial bound")
    cells=tuple((i,v) for i,v in enumerate(t) if v)
    return validate(State(q,h,cells,total,digest(rules),False,(q,dict(cells).get(h,0)) not in T),rules)
def pack(s):
    # G accepts a signed head even though input tape starts at zero.
    # Translation only needs to span nonzero cells. Empty tape gets origin zero.
    if not s.cells:return 0,[]
    origin=s.cells[0][0];span=s.cells[-1][0]-origin+1
    need(span<=MAX_TAPE,"RESUME_BLOCKED: nonzero tape span exceeds original G input capacity")
    t=[0]*span
    for i,v in s.cells:t[i-origin]=v
    return origin,t
def advance(s,rules,chunk,stop_latched=False):
    validate(s,rules)
    need(type(stop_latched)==bool and not stop_latched and not s.stopped and not s.halted,"stopped or halted checkpoint")
    need(bounded_int(chunk,1,min(MAX_CHUNK,s.remaining)),"requested total/chunk budget")
    origin,t=pack(s)
    arg=canonical([s.q,s.h-origin,t,rules,chunk]).decode()
    need(len(arg.encode())<=MAX_ARG,"process argument cap")
    raw=json.loads(invoke(["run",arg]))
    need(type(raw)==list and len(raw)==4,"G run output")
    q,h,items,halt=raw
    need(type(q)==type(h)==int and type(halt)==bool and type(items)==list and len(items)<=MAX_TAPE+MAX_CHUNK,"G result boundary")
    need(all(type(x)==list and len(x)==2 and type(x[0])==type(x[1])==int and 0<=x[1]<=MAX_VALUE and -MAX_COORD<=x[0]+origin<=MAX_COORD for x in items),"G result cells")
    need(items==sorted(items) and len({x[0] for x in items})==len(items),"G result canonical order")
    cells=tuple((i+origin,v) for i,v in items if v)
    # Conserve requested steps, since immutable G does not report actual steps.
    return validate(State(q,h+origin,cells,s.remaining-chunk,s.rules_digest,False,halt),rules)
def stop(s,rules):
    validate(s,rules)
    return dc.replace(s,stopped=True)
def checkpoint(s,rules):
    validate(s,rules)
    payload={"schema":1,"core_sha256":CORE_SHA,"state":dc.asdict(s)}
    return {"payload":payload,"sha256":digest(payload)}
def restore(obj,expected_digest,rules,stop_latched=False):
    # Digest is externally trusted. No claim of authentication or rollback protection.
    need(type(obj)==dict and set(obj)=={"payload","sha256"} and type(expected_digest)==str and obj["sha256"]==expected_digest==digest(obj["payload"]),"checkpoint digest mismatch")
    p=obj["payload"];need(type(p)==dict and set(p)=={"schema","core_sha256","state"} and p["schema"]==1 and p["core_sha256"]==CORE_SHA,"checkpoint identity")
    s=p["state"];need(type(s)==dict and set(s)=={"q","h","cells","remaining","rules_digest","stopped","halted"} and type(s["cells"]) in (tuple,list),"checkpoint schema")
    need(all(type(a) in (tuple,list) for a in s["cells"]),"checkpoint cells")
    need(type(stop_latched)==bool,"external stop state")
    recovered=validate(State(s["q"],s["h"],tuple(tuple(x) for x in s["cells"]),s["remaining"],s["rules_digest"],s["stopped"],s["halted"]),rules)
    return dc.replace(recovered,stopped=True) if stop_latched else recovered
