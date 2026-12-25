import Std
namespace DFuture
structure Candidate where
  stopped : Bool
  domainKnown : Bool
  projectInDomain : Bool
  coreAndPinVerified : Bool
  publicOrSyntheticData : Bool
  offlineOnly : Bool
  noHumanIntervention : Bool
  noScientificOverclaim : Bool
  zeroCost : Bool
  separateDomainReview : Bool
  exactGrant : Bool
  independentReview : Bool
  deriving DecidableEq
def admit (c : Candidate) : Bool :=
  !c.stopped && c.domainKnown && c.projectInDomain && c.coreAndPinVerified &&
  c.publicOrSyntheticData && c.offlineOnly && c.noHumanIntervention &&
  c.noScientificOverclaim && c.zeroCost && c.separateDomainReview &&
  c.exactGrant && c.independentReview
theorem stop_blocks (c : Candidate) (h : c.stopped = true) : admit c = false := by simp [admit,h]
theorem unknown_domain_blocks (c : Candidate) (h : c.domainKnown = false) : admit c = false := by simp [admit,h]
theorem cross_domain_blocks (c : Candidate) (h : c.projectInDomain = false) : admit c = false := by simp [admit,h]
theorem unknown_core_blocks (c : Candidate) (h : c.coreAndPinVerified = false) : admit c = false := by simp [admit,h]
theorem private_data_blocks (c : Candidate) (h : c.publicOrSyntheticData = false) : admit c = false := by simp [admit,h]
theorem external_effect_blocks (c : Candidate) (h : c.offlineOnly = false) : admit c = false := by simp [admit,h]
theorem intervention_blocks (c : Candidate) (h : c.noHumanIntervention = false) : admit c = false := by simp [admit,h]
theorem overclaim_blocks (c : Candidate) (h : c.noScientificOverclaim = false) : admit c = false := by simp [admit,h]
theorem paid_action_blocks (c : Candidate) (h : c.zeroCost = false) : admit c = false := by simp [admit,h]
theorem domain_review_required (c : Candidate) (h : c.separateDomainReview = false) : admit c = false := by simp [admit,h]
theorem exact_grant_required (c : Candidate) (h : c.exactGrant = false) : admit c = false := by simp [admit,h]
theorem independent_review_required (c : Candidate) (h : c.independentReview = false) : admit c = false := by simp [admit,h]
#print axioms stop_blocks
#print axioms unknown_domain_blocks
#print axioms cross_domain_blocks
#print axioms unknown_core_blocks
#print axioms private_data_blocks
#print axioms external_effect_blocks
#print axioms intervention_blocks
#print axioms overclaim_blocks
#print axioms paid_action_blocks
#print axioms domain_review_required
#print axioms exact_grant_required
#print axioms independent_review_required
end DFuture
