import pathlib,sys,unittest,itertools
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
import claim_guard as c
def example(k):
    t,s=c.RULES[k];return {"category":k,"scope":next(iter(s)),"evidence_type":t,"evidence_sha256":"a"*64,"overclaims":False,"operational_authority":False}
class Tests(unittest.TestCase):
    def test_six_non_deployment_labels(self):
        for k in c.RULES:self.assertEqual(c.classify(example(k)),"RECORDABLE_FOR_INDEPENDENT_REVIEW_ONLY")
    def test_no_cross_category_upgrade(self):
        for a,b in itertools.product(c.RULES,repeat=2):
            x=example(a);x["evidence_type"]=example(b)["evidence_type"]
            self.assertEqual(c.classify(x)=="RECORDABLE_FOR_INDEPENDENT_REVIEW_ONLY",a==b)
    def test_ethics_is_not_permission(self):
        x=example("PHILOSOPHICAL_CONCEPT");x["operational_authority"]=True
        self.assertEqual(c.classify(x),"AUTHORITY_NOT_DERIVED")
    def test_formal_proof_not_physical(self):
        x=example("FORMAL_PROOF");x["scope"]="observed_population"
        self.assertEqual(c.classify(x),"EVIDENCE_OR_SCOPE_MISMATCH")
    def test_deployment_block(self):
        x=example("ENGINEERING_PROTOTYPE");x["category"]="ACTUAL_DEPLOYMENT"
        self.assertEqual(c.classify(x),"DEPLOYMENT_REQUIRES_SEPARATE_HUMAN_AUTHORIZATION_AND_REAL_EVIDENCE")
    def test_no_infinite_claim(self):
        x=example("COMPUTER_SIMULATION");x["overclaims"]=True
        self.assertEqual(c.classify(x),"OVERCLAIM_BLOCKED")
if __name__=="__main__":unittest.main()
