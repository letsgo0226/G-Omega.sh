"""G-Language v0.1: bounded typed word language, compiler to the immutable G."""
import ast,hashlib,json,pathlib,subprocess,sys
ROOT=pathlib.Path(__file__).resolve().parent
CORE_SHA="94163fabec72c246048dac1c330f6d8d2e95c929c4c7ed34d8875eacfc20166a"
class Rejected(ValueError):pass
def require(b,m):
    if not b:raise Rejected(m)
def canon(x):return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode()
def sha(x):return hashlib.sha256(canon(x)).hexdigest()
def locate():
    for p in (ROOT.parents[1]/"research/g-omega-1317/G-Omega.sh",ROOT.parents[1]/"G-Omega.sh"):
        if p.is_file():
            b=p.read_bytes()
            require(len(b)==1317 and hashlib.sha256(b).hexdigest()==CORE_SHA,"immutable G mismatch")
            require(hashlib.sha1(b"blob 1317\0"+b).hexdigest()=="592fe64bd5be2d785df035249272f3e1dc52dad5","G blob mismatch")
            return p
    raise Rejected("canonical G unavailable")
OPS={ast.Add:"add",ast.Sub:"sub",ast.Mult:"mul",ast.FloorDiv:"div",ast.Mod:"mod",
     ast.Eq:"eq",ast.NotEq:"ne",ast.Lt:"lt",ast.LtE:"le",ast.Gt:"gt",ast.GtE:"ge"}
# General finite operation tables, never evaluated on concrete runtime input by the runner.
def table(op,a,b,m):
    if op=="add":return (a+b)%m
    if op=="sub":return (a-b)%m
    if op=="mul":return a*b%m
    if op=="div":return a//b if b else None
    if op=="mod":return a%b if b else None
    if op=="eq":return int(a==b)
    if op=="ne":return int(a!=b)
    if op=="lt":return int(a<b)
    if op=="le":return int(a<=b)
    if op=="gt":return int(a>b)
    if op=="ge":return int(a>=b)
    raise Rejected("unknown operation")
def typ(n):
    require(isinstance(n,ast.Name) and n.id in ("int","bool"),"type annotation int/bool required")
    return n.id
class Lower:
    def __init__(self,source,bits):
        require(type(source)==str and len(source.encode())<=4096,"source bound")
        require(type(bits)==int and 2<=bits<=4,"word width 2..4")
        self.m=1<<bits;self.bits=bits
        tree=ast.parse(source)
        require(sum(1 for _ in ast.walk(tree))<=256,"AST bound")
        self.tree=tree;self.vars={};self.fn={};self.code=[];self.slots=[];self.inputs={};self.outputs=[];self.lits={};self.fuel=512
    def spend(self):
        self.fuel-=1;require(self.fuel>=0,"compile work bound")
    def slot(self,t,value=0):
        require(len(self.slots)<64,"tape cell bound")
        i=len(self.slots);self.slots.append([t,value]);return i
    def lit(self,t,v):
        require((t=="int" and 0<=v<self.m) or (t=="bool" and v in (0,1)),"literal out of range")
        k=t,v
        if k not in self.lits:self.lits[k]=self.slot(t,v)
        return self.lits[k]
    def emit(self,*x):
        require(len(self.code)<64,"IR instruction bound")
        self.code.append(list(x));return len(self.code)-1
    def expr(self,n,env=None,dest=None,depth=0):
        self.spend();require(depth<16,"expression depth bound")
        env=self.vars if env is None else env
        if isinstance(n,ast.Constant) and type(n.value) in (int,bool):
            t="bool" if type(n.value)==bool else "int";a=self.lit(t,int(n.value))
        elif isinstance(n,ast.Name):
            require(n.id in env,"undefined name");a=env[n.id];t=self.slots[a][0]
        elif isinstance(n,(ast.BinOp,ast.Compare)):
            if isinstance(n,ast.BinOp):l,r,op=n.left,n.right,type(n.op)
            else:
                require(len(n.ops)==len(n.comparators)==1,"chained comparisons unsupported")
                l,r,op=n.left,n.comparators[0],type(n.ops[0])
            require(op in OPS,"operation unsupported")
            a,ta=self.expr(l,env,depth=depth+1);b,tb=self.expr(r,env,depth=depth+1)
            require(ta==tb and (ta=="int" or op in (ast.Eq,ast.NotEq)),"typed operands")
            t="bool" if isinstance(n,ast.Compare) else "int"
            if dest is None:dest=self.slot(t)
            require(self.slots[dest][0]==t,"result type")
            self.emit("bin",OPS[op],a,b,dest);return dest,t
        elif isinstance(n,ast.Call) and isinstance(n.func,ast.Name):
            require(n.func.id in self.fn and not n.keywords,"only defined pure functions")
            formals,ret,body=self.fn[n.func.id]
            require(len(formals)==len(n.args) and depth<12,"arity/depth")
            local={}
            for (name,ft),arg in zip(formals,n.args):
                a,at=self.expr(arg,env,depth=depth+1);require(at==ft,"argument type");local[name]=a
            a,t=self.expr(body,local,dest,depth+1);require(t==ret,"return type");return a,t
        else:raise Rejected("expression unsupported")
        if dest is not None:
            require(self.slots[dest][0]==t,"assignment type")
            if a!=dest:self.emit("copy",a,dest)
            return dest,t
        return a,t
    def stmts(self,body,inner=False):
        for n in body:
            self.spend()
            if isinstance(n,ast.FunctionDef):
                require(not inner and not n.decorator_list and n.returns is not None and len(n.body)==1 and isinstance(n.body[0],ast.Return) and n.body[0].value is not None,"single-expression pure function")
                ar=n.args;require(not(ar.posonlyargs or ar.kwonlyargs or ar.vararg or ar.kwarg or ar.defaults or ar.kw_defaults),"fixed typed parameters")
                p=[(a.arg,typ(a.annotation)) for a in ar.args];require(len(p)<=4 and len(set(k for k,_ in p))==len(p) and n.name not in self.fn and n.name not in ("input","print","range"),"function name/arity")
                self.fn[n.name]=(p,typ(n.returns),n.body[0].value)
            elif isinstance(n,ast.AnnAssign):
                require(not inner and isinstance(n.target,ast.Name) and n.value is not None,"top-level declaration")
                k=n.target.id;t=typ(n.annotation);require(k not in self.vars and k not in ("input","print","range"),"duplicate/reserved variable")
                a=self.slot(t)
                if isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and n.value.func.id=="input":
                    require(not n.value.args and not n.value.keywords,"input() takes no arguments");self.inputs[k]=a
                else:self.expr(n.value,dest=a)
                self.vars[k]=a
            elif isinstance(n,ast.Assign):
                require(len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in self.vars,"assignment target")
                self.expr(n.value,dest=self.vars[n.targets[0].id])
            elif isinstance(n,ast.If):
                a,t=self.expr(n.test);require(t=="bool","boolean condition")
                j=self.emit("branch",a,None,None);self.code[j][2]=len(self.code)
                self.stmts(n.body,True);k=self.emit("jump",None);self.code[j][3]=len(self.code)
                self.stmts(n.orelse,True);self.code[k][1]=len(self.code)
            elif isinstance(n,ast.For):
                require(isinstance(n.target,ast.Name) and n.target.id=="_" and not n.orelse and isinstance(n.iter,ast.Call) and isinstance(n.iter.func,ast.Name) and n.iter.func.id=="range" and not n.iter.keywords and len(n.iter.args)==1 and isinstance(n.iter.args[0],ast.Constant) and type(n.iter.args[0].value)==int and 0<=n.iter.args[0].value<=4,"bounded for _ in range(0..4)")
                for _ in range(n.iter.args[0].value):self.stmts(n.body,True)
            elif isinstance(n,ast.Expr) and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and n.value.func.id=="print":
                require(not inner and len(n.value.args)==1 and not n.value.keywords,"top-level single print")
                a,t=self.expr(n.value.args[0]);b=self.slot(t);self.emit("copy",a,b);self.outputs.append(b)
            else:raise Rejected("statement unsupported")
    def lower(self):
        self.stmts(self.tree.body)
        require(self.outputs,"at least one print")
        return {"schema":1,"bits":self.bits,"slots":self.slots,"inputs":self.inputs,"outputs":self.outputs,"code":self.code}
def lower(source,bits=3):return Lower(source,bits).lower()
class TM:
    def __init__(self,ir):
        self.ir=ir;self.m=1<<ir["bits"];self.rules=[];self.cache={};self.next=0
        self.entries=[self.state() for _ in range(len(ir["code"])+1)]
        self.halt=self.entries[-1];self.error=self.state()
    def state(self):
        q=self.next;self.next+=1;return q
    def rule(self,q,a,n,b,d):
        require(len(self.rules)<4096,"G's 4096-rule cap; reduce width/program")
        self.rules.append([q,a,n,b,d])
    def seek(self,src,dst,next):
        if src==dst:return next
        k=src,dst,next
        if k in self.cache:return self.cache[k]
        delta=1 if dst>src else -1;q=self.state()
        tail=self.seek(src+delta,dst,next)
        for a in range(self.m):self.rule(q,a,tail,a,delta)
        self.cache[k]=q;return q
    def change(self,src,dst,value,next):
        if value is None:return self.error
        k="write",src,dst,value,next
        if k in self.cache:return self.cache[k]
        q=self.state();tail=self.seek(dst,0,next)
        for a in range(self.m):self.rule(q,a,tail,value,0)
        start=self.seek(src,dst,q);self.cache[k]=start;return start
    def link(self,q,n):
        for a in range(self.m):self.rule(q,a,n,a,0)
    def compile(self):
        for i,row in enumerate(self.ir["code"]):
            q=self.entries[i];n=self.entries[i+1];kind,*r=row
            if kind=="jump":self.link(q,self.entries[r[0]])
            elif kind=="branch":
                a,yes,no=r;read=self.state()
                for v in (0,1):self.rule(read,v,self.seek(a,0,self.entries[yes if v else no]),v,0)
                self.link(q,self.seek(0,a,read))
            elif kind=="copy":
                a,dst=r;read=self.state()
                for v in range(self.m):self.rule(read,v,self.change(a,dst,v,n),v,0)
                self.link(q,self.seek(0,a,read))
            elif kind=="bin":
                op,a,b,dst=r;read=self.state()
                for v in range(self.m):
                    inner=self.state()
                    for w in range(self.m):self.rule(inner,w,self.change(b,dst,table(op,v,w,self.m),n),w,0)
                    self.rule(read,v,self.seek(a,b,inner),v,0)
                self.link(q,self.seek(0,a,read))
            else:raise Rejected("bad IR")
        require(len({(r[0],r[1]) for r in self.rules})==len(self.rules),"nondeterministic compiler")
        return {"ir":self.ir,"rules":self.rules,"halt":self.halt,"error":self.error,"core_sha256":CORE_SHA,"max_steps":100000}
def compile_source(source,bits=3):return TM(lower(source,bits)).compile()
def initial(p,inputs):
    ir=p["ir"];require(type(inputs)==dict and set(inputs)==set(ir["inputs"]),"exact input keys")
    t=[v for _,v in ir["slots"]]
    for k,a in ir["inputs"].items():
        v=inputs[k];ty=ir["slots"][a][0]
        require((ty=="bool" and type(v)==bool) or (ty=="int" and type(v)==int and 0<=v<1<<ir["bits"]),"input type/range")
        t[a]=int(v)
    return {"program":sha(p),"q":0,"h":0,"t":t,"remaining":p["max_steps"],"halted":False}
def encode_ir(ir):
    b=canon(ir);require(len(b)<=8192,"IR encoding bound")
    return hex(int.from_bytes(b"\1"+b,"big"))
def decode_ir(encoded):
    require(type(encoded)==str and encoded.startswith("0x1") and len(encoded)<=16387,"IR encoding bound")
    b=subprocess.check_output(["sh",str(locate()),"decode",encoded],timeout=5)
    ir=json.loads(b);require(canon(ir)==b and encode_ir(ir)==encoded,"noncanonical IR encoding")
    return ir
def checkpoint(s):return {"state":s,"digest":sha(s)}
def restore(p,c,trusted):
    require(type(c)==dict and set(c)=={"state","digest"} and trusted==c["digest"]==sha(c["state"]),"checkpoint digest mismatch")
    s=c["state"];require(type(s)==dict and set(s)=={"program","q","h","t","remaining","halted"} and s["program"]==sha(p),"checkpoint program mismatch")
    require(type(s["q"])==type(s["h"])==type(s["remaining"])==int and type(s["halted"])==bool and 0<=s["remaining"]<=100000 and 0<=s["h"]<len(p["ir"]["slots"]) and s["q"] in {p["halt"],p["error"]}|{r[0] for r in p["rules"]},"checkpoint state")
    require(type(s["t"])==list and len(s["t"])==len(p["ir"]["slots"]) and all(type(v)==int and 0<=v<1<<p["ir"]["bits"] for v in s["t"]),"checkpoint tape")
    return s
def step(p,s,budget):
    require(type(budget)==int and 1<=budget<=s["remaining"] and not s["halted"],"remaining budget")
    arg=json.dumps([s["q"],s["h"],s["t"],p["rules"],budget],separators=(",",":"))
    require(len(arg.encode())<120000,"argument bound")
    raw=subprocess.check_output(["sh",str(locate()),"run",arg],timeout=5)
    q,h,t,halted=json.loads(raw)
    require(type(h)==int and 0<=h<len(s["t"]) and len(t)==len(s["t"]) and [k for k,v in t]==list(range(len(s["t"]))),"tape boundary")
    require(all(type(v)==int and 0<=v<1<<p["ir"]["bits"] for k,v in t),"tape symbol")
    return {"program":sha(p),"q":q,"h":h,"t":[v for k,v in t],"remaining":s["remaining"]-budget,"halted":halted}
def output(p,s):
    require(s["halted"] and s["q"]==p["halt"],"division by zero, invalid halt or exhausted budget")
    return [bool(s["t"][i]) if p["ir"]["slots"][i][0]=="bool" else s["t"][i] for i in p["ir"]["outputs"]]
def run(source,inputs,bits=3):
    p=compile_source(source,bits);s=step(p,initial(p,inputs),100000)
    return output(p,s),p,s
def main():
    require(len(sys.argv)==4,"usage: python3 gl.py SOURCE INPUT_JSON BITS")
    f=pathlib.Path(sys.argv[1]);require(f.stat().st_size<=4096,"source bound")
    source=f.read_text();require(len(sys.argv[2])<=4096,"input bound")
    result,p,s=run(source,json.loads(sys.argv[2]),int(sys.argv[3]))
    print(json.dumps({"output":result,"rules":len(p["rules"]),"program_sha256":sha(p),"checkpoint":checkpoint(s)},sort_keys=True))
if __name__=="__main__":
    try:main()
    except (Rejected,SyntaxError,RecursionError) as e:sys.exit("REJECTED: "+str(e))
