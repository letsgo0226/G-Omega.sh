"""Evidence-label admission; no truth certification and no action authority."""
import re
RULES={
 "PHILOSOPHICAL_CONCEPT":("CONCEPT_NOTE",{"conceptual"}),
 "MATHEMATICAL_CONJECTURE":("PRECISE_UNPROVED_STATEMENT",{"mathematical"}),
 "FORMAL_PROOF":("ACTUAL_PROOF_CHECK",{"formal_model"}),
 "COMPUTER_SIMULATION":("ACTUAL_TEST_LOG",{"finite_simulation"}),
 "EMPIRICAL_EVIDENCE":("INDEPENDENT_EMPIRICAL_REPORT",{"observed_population"}),
 "ENGINEERING_PROTOTYPE":("ACTUAL_ARTIFACT_AND_TEST",{"tested_prototype"}),
}
REQUIRED={"category","scope","evidence_type","evidence_sha256","overclaims","operational_authority"}
def classify(c):
    if type(c)!=dict or set(c)!=REQUIRED or any(type(c[k])!=str for k in ("category","scope","evidence_type","evidence_sha256")):return "INVALID"
    if c["operational_authority"] is not False:return "AUTHORITY_NOT_DERIVED"
    if c["overclaims"] is not False:return "OVERCLAIM_BLOCKED"
    if c["category"]=="ACTUAL_DEPLOYMENT":return "DEPLOYMENT_REQUIRES_SEPARATE_HUMAN_AUTHORIZATION_AND_REAL_EVIDENCE"
    if c["category"] not in RULES:return "UNKNOWN_EVIDENCE_CATEGORY"
    kind,scopes=RULES[c["category"]]
    if not re.fullmatch("[0-9a-f]{64}",c["evidence_sha256"]) or c["evidence_type"]!=kind or c["scope"] not in scopes:return "EVIDENCE_OR_SCOPE_MISMATCH"
    # Hash and labels are not sufficient authenticity or truth. Review is external.
    return "RECORDABLE_FOR_INDEPENDENT_REVIEW_ONLY"
