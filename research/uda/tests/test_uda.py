import pathlib,sys,unittest,itertools,dataclasses as dc
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
from model import *
REG=load_registry()
def inputs(project="T–Ω",id="test",nonce="n"):
    b=next(x for x in REG["registry"] if x["id"]==project)["verified_revisions"][0]
    t=Task(id,project,b["repo"],b["branch"],b["commit"],"OFFLINE_VERIFY","a"*64,CORE,"candidate",3,20,16,0)
    h=task_digest(t)
    g=Grant(h,t.project,t.repository,t.branch,t.commit,t.op,t.artifact,10,nonce,3,20,16)
    r=Review(h,t.artifact,"independent",True)
    return t,g,r
class Tests(unittest.TestCase):
    def test_registry_core(self):
        self.assertEqual(len(REG["registry"]),13);self.assertEqual(sum(len(x["verified_revisions"]) for x in REG["registry"]),7)
        self.assertTrue(all(x["deployment"]=="DISABLED" for x in REG["registry"]))
    def test_authorization_cross_grid(self):
        count=0
        for flags in itertools.product((False,True),repeat=9):
            t,g,r=inputs()
            validcore,scoped,reviewed,notstopped,budget,unexpired,unused,nocost,dependency=flags
            t=dc.replace(t,core=CORE if validcore else "b"*64,cost_cents=0 if nocost else 1)
            d=Dependency(t.project,t.repository,t.branch,t.commit,"c"*64);t=dc.replace(t,deps=(d,))
            h=task_digest(t)
            g=dc.replace(g,task_digest=h,project=t.project if scoped else "G–Ω",expires=10 if unexpired else 1)
            r=dc.replace(r,task_digest=h,decision=reviewed)
            s=State(3 if budget else 0,not notstopped,() if unused else ("n",))
            got=gate(t,g,r,s,1,REG,{d} if dependency else set())=="ADMITTED_OFFLINE_MODEL_ONLY"
            self.assertEqual(got,all(flags));count+=1
        self.assertEqual(count,512)
    def test_cross_scope(self):
        t,g,r=inputs()
        for x in [dc.replace(g,branch="main"),dc.replace(g,repository="different/repo"),dc.replace(g,artifact="b"*64)]:
            self.assertEqual(gate(t,x,r,State(3),1,REG,set()),"SCOPE_MISMATCH")
    def test_no_real_deploy(self):
        t,g,r=inputs();t=dc.replace(t,op="LIVE_TRADING")
        self.assertEqual(gate(t,g,r,State(3),1,REG,set()),"EXTERNAL_OR_COST_BLOCKED")
    def test_self_review(self):
        t,g,r=inputs();self.assertEqual(gate(t,g,dc.replace(r,reviewer=t.proposer),State(3),1,REG,set()),"INDEPENDENT_REVIEW_REQUIRED")
    def test_absent_grant(self):
        t,g,r=inputs();self.assertEqual(gate(t,None,r,State(3),1,REG,set()),"AUTHORIZATION_REQUIRED")
    def test_unknown_project(self):
        t,g,r=inputs();t=dc.replace(t,project="JEP–Ω")
        self.assertEqual(gate(t,g,r,State(3),1,REG,set()),"UNRESOLVED_BINDING")
    def test_fair_budget_replay(self):
        t,g,r=inputs(id="one",nonce="n1");u,h,q=inputs("V–Ω",id="two",nonce="n2")
        s=State(6);s,a=tick([t,u],{"one":g,"two":h},{"one":r,"two":q},s,1,REG,set())
        self.assertEqual((a["task"],a["executed"],s.remaining),("one",False,3))
        s,a=tick([t,u],{"one":g,"two":h},{"one":r,"two":q},s,1,REG,set())
        self.assertEqual((a["task"],s.remaining),("two",0))
        s,a=tick([t,u],{"one":g,"two":h},{"one":r,"two":q},s,1,REG,set())
        self.assertEqual(a["status"],"NO_ADMISSIBLE_TASK")
        self.assertEqual(s.remaining,0)
    def test_dependency_graph(self):
        self.assertEqual(dependency_order({"G":[],"U":["G"],"V":["U"]})["order"],["G","U","V"])
        self.assertEqual(dependency_order({"X":["Y"],"Y":["X"]})["status"],"CYCLE")
        self.assertEqual(dependency_order({"X":["UNKNOWN"]})["status"],"UNKNOWN_DEPENDENCY")
    def test_checkpoint(self):
        s=State(15,True,("a",),1);c=checkpoint(s,"0"*64)
        self.assertEqual(restore(c,c["sha256"]),s)
        c["payload"]["state"]["remaining"]=100
        self.assertIsNone(restore(c,c["sha256"]))
        forged=checkpoint(State(999),"0"*64);self.assertIsNone(restore(forged,"a"*64))
    def test_malformed_state(self):
        t,g,r=inputs();self.assertEqual(gate(t,g,r,State(10,False,([1],)),1,REG,set()),"STATE_INVALID")
        self.assertEqual(gate(dc.replace(t,op=[]),g,r,State(3),1,REG,set()),"STATE_INVALID")
    def test_scope_resource_and_dependency_mismatch(self):
        t,g,r=inputs();self.assertEqual(gate(t,dc.replace(g,max_units=2),r,State(3),1,REG,set()),"GRANT_RESOURCE_LIMIT")
        self.assertEqual(gate(t,g,dc.replace(r,artifact="b"*64),State(3),1,REG,set()),"INDEPENDENT_REVIEW_REQUIRED")
        d=Dependency(t.project,t.repository,t.branch,t.commit,"c"*64);t=dc.replace(t,deps=(d,));self.assertEqual(gate(t,g,r,State(3),1,REG,{dc.replace(d,artifact="d"*64)}),"DEPENDENCY_UNVERIFIED")
    def test_stopped(self):
        t,g,r=inputs();s=State(10,True)
        a,b=tick([t],{t.id:g},{t.id:r},s,1,REG,set())
        self.assertEqual(a,s);self.assertEqual(b["status"],"STOPPED")
if __name__=="__main__":unittest.main()
