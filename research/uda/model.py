"""UDA finite, offline admission model. Does not execute modules or confer tool permissions."""
import dataclasses as dc,hashlib,json,re,pathlib
CORE="94163fabec72c246048dac1c330f6d8d2e95c929c4c7ed34d8875eacfc20166a"
OPS=frozenset(("OFFLINE_READ","OFFLINE_SIMULATE","OFFLINE_VERIFY","LOCAL_ARCHIVE"))
MAX_TASKS=64;MAX_UNITS=100000;MAX_SECONDS=180;MAX_MEMORY_MB=512
P=pathlib.Path(__file__).resolve().parent
def canonical(x):return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=False,allow_nan=False).encode()
def digest(x):return hashlib.sha256(canonical(x)).hexdigest()
def sha(s):return type(s)==str and bool(re.fullmatch("[0-9a-f]{64}",s))
def revision(s):return type(s)==str and bool(re.fullmatch("[0-9a-f]{40}",s))
@dc.dataclass(frozen=True)
class Dependency:
    project:str; repository:str; branch:str; commit:str; artifact:str
@dc.dataclass(frozen=True)
class Task:
    id:str; project:str; repository:str; branch:str; commit:str
    op:str; artifact:str; core:str; proposer:str
    units:int; seconds:int; memory_mb:int; cost_cents:int
    deps:tuple=()
@dc.dataclass(frozen=True)
class Grant:
    task_digest:str; project:str; repository:str; branch:str; commit:str; op:str
    artifact:str; expires:int; nonce:str; max_units:int; max_seconds:int; max_memory_mb:int
@dc.dataclass(frozen=True)
class Review:
    task_digest:str; artifact:str; reviewer:str; decision:bool
@dc.dataclass(frozen=True)
class State:
    remaining:int; stopped:bool=False; used:tuple=(); cursor:int=0
def task_digest(t):return digest(dc.asdict(t))
def bindings(reg):
    return {(m["id"],r["repo"],r["branch"],r["commit"]) for m in reg["registry"] for r in m["verified_revisions"] if r["exact_core"] is True and r["sha256"]==CORE}
def valid_int(x,l,h):return type(x)==int and l<=x<=h
def gate(t,g,r,s,now,reg,verified_dependencies):
    # Caller supplies trusted grant/review/checkpoint evidence out of band.
    # A candidate never creates its own authority. This model is not actual tool authorization.
    if not isinstance(s,State) or not isinstance(t,Task):return "STATE_INVALID"
    if type(s.stopped)!=bool or s.stopped:return "STOPPED"
    if not valid_int(s.remaining,0,MAX_UNITS) or type(s.used)!=tuple or len(s.used)>MAX_TASKS or any(type(x)!=str or not x or len(x)>100 for x in s.used) or len(set(s.used))!=len(s.used):return "STATE_INVALID"
    if any(type(x)!=str or not x or len(x)>256 for x in (t.id,t.project,t.repository,t.branch,t.commit,t.op,t.artifact,t.core,t.proposer)):return "STATE_INVALID"
    if t.op not in OPS or t.cost_cents!=0 or type(t.cost_cents)!=int:return "EXTERNAL_OR_COST_BLOCKED"
    if t.core!=CORE or not sha(t.artifact) or not revision(t.commit):return "INTEGRITY_INVALID"
    if (t.project,t.repository,t.branch,t.commit) not in bindings(reg):return "UNRESOLVED_BINDING"
    if not valid_int(t.units,1,MAX_UNITS) or not valid_int(t.seconds,1,MAX_SECONDS) or not valid_int(t.memory_mb,1,MAX_MEMORY_MB) or t.units>s.remaining:return "RESOURCE_LIMIT"
    if type(t.deps)!=tuple or len(t.deps)>MAX_TASKS:return "DEPENDENCY_INVALID"
    if not all(isinstance(d,Dependency) and sha(d.artifact) and revision(d.commit) and (d.project,d.repository,d.branch,d.commit) in bindings(reg) and d in verified_dependencies for d in t.deps):return "DEPENDENCY_UNVERIFIED"
    h=task_digest(t)
    if g is None or not isinstance(g,Grant):return "AUTHORIZATION_REQUIRED"
    if (g.task_digest,g.project,g.repository,g.branch,g.commit,g.op,g.artifact)!=(h,t.project,t.repository,t.branch,t.commit,t.op,t.artifact):return "SCOPE_MISMATCH"
    if not valid_int(now,0,10**12) or not valid_int(g.expires,0,10**12) or now>=g.expires:return "AUTHORIZATION_EXPIRED"
    if type(g.nonce)!=str or not g.nonce or len(g.nonce)>100 or g.nonce in s.used or len(s.used)>=MAX_TASKS:return "NONCE_REJECTED"
    if not valid_int(g.max_units,t.units,MAX_UNITS) or not valid_int(g.max_seconds,t.seconds,MAX_SECONDS) or not valid_int(g.max_memory_mb,t.memory_mb,MAX_MEMORY_MB):return "GRANT_RESOURCE_LIMIT"
    if r is None or not isinstance(r,Review) or r.task_digest!=h or r.artifact!=t.artifact or r.decision is not True or type(r.reviewer)!=str or not r.reviewer or r.reviewer==t.proposer:return "INDEPENDENT_REVIEW_REQUIRED"
    return "ADMITTED_OFFLINE_MODEL_ONLY"
def tick(tasks,grants,reviews,state,now,registry,proofs):
    if type(tasks) not in (list,tuple) or len(tasks)>MAX_TASKS or any(not isinstance(t,Task) or type(t.id)!=str for t in tasks) or len({t.id for t in tasks})!=len(tasks):raise ValueError("finite unique tasks required")
    if not isinstance(state,State):return state,{"status":"STATE_INVALID","executed":False}
    if state.stopped or not tasks:return state,{"status":"STOPPED" if state.stopped else "EMPTY","executed":False}
    if not valid_int(state.cursor,0,MAX_TASKS):return state,{"status":"STATE_INVALID","executed":False}
    audit=[]
    for k in range(len(tasks)):
        i=(state.cursor+k)%len(tasks);t=tasks[i];g=grants.get(t.id);r=reviews.get(t.id)
        decision=gate(t,g,r,state,now,registry,proofs)
        audit.append((t.id,decision))
        if decision=="ADMITTED_OFFLINE_MODEL_ONLY":
            nxt=State(state.remaining-t.units,False,state.used+(g.nonce,),(i+1)%len(tasks))
            return nxt,{"status":decision,"task":t.id,"artifact":t.artifact,"audit":audit,"executed":False}
    return dc.replace(state,cursor=(state.cursor+1)%len(tasks)),{"status":"NO_ADMISSIBLE_TASK","audit":audit,"executed":False}
def dependency_order(graph):
    if type(graph)!=dict or len(graph)>MAX_TASKS or any(type(k)!=str or type(v) not in (list,tuple) or len(v)>MAX_TASKS for k,v in graph.items()):raise ValueError("graph bound")
    if any(x not in graph for v in graph.values() for x in v):return {"status":"UNKNOWN_DEPENDENCY","order":[]}
    remain={k:set(v) for k,v in graph.items()};out=[]
    for _ in range(len(graph)):
        ready=sorted(k for k,v in remain.items() if not v)
        if not ready:break
        k=ready[0];out.append(k);remain.pop(k)
        for v in remain.values():v.discard(k)
    if remain:return {"status":"CYCLE","order":[]}
    return {"status":"FINITE_DAG","order":out}
def checkpoint(state,parent_digest):
    if not sha(parent_digest):raise ValueError("parent digest")
    p={"state":dc.asdict(state),"parent_digest":parent_digest,"core":CORE}
    return {"payload":p,"sha256":digest(p)}
def restore(obj,trusted_digest):
    # Trusted digest is from an independent checkpoint record; hash alone is not authenticity.
    try:
        if not sha(trusted_digest) or obj["sha256"]!=trusted_digest or digest(obj["payload"])!=trusted_digest:return None
        p=obj["payload"]
        if p["core"]!=CORE or not sha(p["parent_digest"]):return None
        s=p["state"];u=s["used"]
        if not valid_int(s["remaining"],0,MAX_UNITS) or type(s["stopped"])!=bool or type(u) not in (list,tuple) or len(u)>MAX_TASKS or any(type(x)!=str or not x or len(x)>100 for x in u) or len(set(u))!=len(u) or not valid_int(s["cursor"],0,MAX_TASKS):return None
        return State(s["remaining"],s["stopped"],tuple(u),s["cursor"])
    except (KeyError,TypeError,ValueError):return None
def load_registry():return json.loads((P/"registry.json").read_text())
