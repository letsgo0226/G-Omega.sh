import pathlib,sys,unittest,itertools,dataclasses as dc
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
import portfolio as p
from portfolio import uda
P=p.load()
def make(domain="reading_education",project="R–Ω",id="task"):
    q=next(q for q in P["projects"] if q["id"]==project);v=q["verified_revisions"][0]
    t=uda.Task(id,project,v["repo"],v["branch"],v["commit"],"OFFLINE_VERIFY","a"*64,uda.CORE,"candidate",3,10,16,0)
    x=p.Proposal(domain,t,"SYNTHETIC","OFFLINE_ONLY","NONE",False)
    g=uda.Grant(uda.task_digest(t),t.project,t.repository,t.branch,t.commit,t.op,t.artifact,10,"n",3,10,16)
    r=uda.Review(uda.task_digest(t),t.artifact,"reviewer",True)
    d=p.DomainReview(p.proposal_digest(x),"domain reviewer",True)
    return x,d,g,r
class Tests(unittest.TestCase):
    def test_registry(self):
        self.assertEqual(len(P["domains"]),12);self.assertEqual(len(P["projects"]),15)
        self.assertEqual(sum(len(x["verified_revisions"]) for x in P["projects"]),9)
        self.assertEqual(len({d["id"] for d in P["domains"]}),12)
        self.assertTrue(all(x["deployment"]=="DISABLED" and x["authority"].startswith("NONE") for x in P["projects"]))
        self.assertTrue(all(v["exact_core"] for x in P["projects"] for v in x["verified_revisions"]))
    def test_candidate_no_authority(self):
        x,d,g,r=make()
        self.assertEqual(p.preflight(x,uda.State(10),P),"CANDIDATE_FOR_INDEPENDENT_REVIEW")
        self.assertEqual(p.admit(x,None,None,None,uda.State(10),1,P,set()),"DOMAIN_REVIEW_REQUIRED")
        self.assertEqual(p.admit(x,d,None,r,uda.State(10),1,P,set()),"AUTHORIZATION_REQUIRED")
        self.assertEqual(p.admit(x,d,g,r,uda.State(10),1,P,set()),"ADMITTED_OFFLINE_MODEL_ONLY")
    def test_independent_grid(self):
        count=0
        for flags in itertools.product((False,True),repeat=10):
            domain,scope,data,effect,impact,truth,domain_review,grant,review,stop=flags
            x,d,g,r=make()
            t=dc.replace(x.task,project=x.task.project if scope else "T–Ω")
            x=dc.replace(x,domain=x.domain if domain else "UNKNOWN",task=t,data_class="SYNTHETIC" if data else "PRIVATE",effect="OFFLINE_ONLY" if effect else "LIVE",human_impact="NONE" if impact else "HUMAN",scientific_overclaim=not truth)
            d=dc.replace(d,proposal_digest=p.proposal_digest(x),approved=domain_review)
            got=p.admit(x,d,g if grant else None,r if review else None,uda.State(3,not stop),1,P,set())=="ADMITTED_OFFLINE_MODEL_ONLY"
            self.assertEqual(got,all(flags));count+=1
        self.assertEqual(count,1024)
    def test_domain_replay(self):
        x,d,g,r=make("ai_computation","G–Language")
        y=dc.replace(x,domain="reading_education")
        self.assertEqual(p.admit(y,d,g,r,uda.State(10),1,P,set()),"DOMAIN_REVIEW_REQUIRED")
    def test_stop_priority(self):
        x,d,g,r=make()
        self.assertEqual(p.admit(x,d,g,r,uda.State(10,True),1,P,set()),"STOPPED")
    def test_replay_and_expiry(self):
        x,d,g,r=make()
        self.assertNotEqual(p.admit(x,d,g,r,uda.State(10,False,("n",)),1,P,set()),"ADMITTED_OFFLINE_MODEL_ONLY")
        self.assertNotEqual(p.admit(x,d,g,r,uda.State(10),10,P,set()),"ADMITTED_OFFLINE_MODEL_ONLY")
    def test_self_review(self):
        x,d,g,r=make()
        self.assertEqual(p.admit(x,dc.replace(d,reviewer=x.task.proposer),g,r,uda.State(10),1,P,set()),"DOMAIN_REVIEW_REQUIRED")
    def test_real_actions(self):
        x,d,g,r=make()
        for effect in ("REAL_TRADE","REAL_PAYMENT","MEDICAL_INTERVENTION","DEVICE_CONTROL","EXTERNAL_SIGNAL","UNAUTHORIZED_PUBLICATION","POLITICAL_MANIPULATION","DEPLOYMENT"):
            self.assertEqual(p.preflight(dc.replace(x,effect=effect),uda.State(10),P),"EXTERNAL_OR_HUMAN_IMPACT_BLOCKED")
    def test_domain_plan(self):
        x,*_=make("reading_education","R–Ω","1")
        y,*_=make("economic","T–Ω","2")
        z=p.plan([y,x],uda.State(10),P)
        self.assertEqual([a["id"] for a in z],["1","2"])
        self.assertTrue(all(not a["executed"] and not a["authorization_inherited"] for a in z))
        with self.assertRaises(ValueError):p.plan([x,x],uda.State(10),P)
    def test_malformed(self):
        x,d,g,r=make()
        self.assertEqual(p.preflight(dc.replace(x,task=dc.replace(x.task,op=[])),uda.State(10),P),"INVALID")
        self.assertEqual(p.preflight(dc.replace(x,domain=[]),uda.State(10),P),"INVALID")
    def test_cost_core_unresolved(self):
        x,d,g,r=make()
        self.assertEqual(p.preflight(dc.replace(x,task=dc.replace(x.task,cost_cents=1)),uda.State(10),P),"EXTERNAL_OR_COST_BLOCKED")
        self.assertEqual(p.preflight(dc.replace(x,task=dc.replace(x.task,core="0"*64)),uda.State(10),P),"CORE_MISMATCH")
        self.assertEqual(p.preflight(dc.replace(x,task=dc.replace(x.task,commit="0"*40)),uda.State(10),P),"UNRESOLVED_BINDING")
if __name__=="__main__":unittest.main()
