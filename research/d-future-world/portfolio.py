"""D–Omega future-world research portfolio: pure offline preflight, never executes tasks."""
import dataclasses as dc,json,pathlib,sys
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/"uda"))
import model as uda
P=pathlib.Path(__file__).resolve().parent
def load():return json.loads((P/"portfolio.json").read_text())
def derived_registry(portfolio):return {"registry":portfolio["projects"]}
@dc.dataclass(frozen=True)
class Proposal:
    domain:str
    task:uda.Task
    data_class:str
    effect:str
    human_impact:str
    scientific_overclaim:bool
@dc.dataclass(frozen=True)
class DomainReview:
    proposal_digest:str
    reviewer:str
    approved:bool
def proposal_digest(p):return uda.digest(dc.asdict(p))
def preflight(p,s,portfolio):
    # Abstract model only: metadata validity is not evidence of actual safety.
    if not isinstance(p,Proposal) or not isinstance(s,uda.State):return "INVALID"
    if s.stopped is not False:return "STOPPED"
    if not isinstance(p.task,uda.Task) or any(type(x)!=str for x in (p.domain,p.data_class,p.effect,p.human_impact,p.task.project,p.task.repository,p.task.branch,p.task.commit,p.task.op,p.task.core)):return "INVALID"
    d=next((d for d in portfolio["domains"] if d["id"]==p.domain),None)
    if d is None:return "UNKNOWN_DOMAIN"
    if p.task.project not in d["projects"]:return "CROSS_DOMAIN_BLOCKED"
    if p.data_class not in ("SYNTHETIC","PUBLIC_AUTHORIZED"):return "DATA_BLOCKED"
    if p.effect!="OFFLINE_ONLY" or p.human_impact!="NONE":return "EXTERNAL_OR_HUMAN_IMPACT_BLOCKED"
    if p.scientific_overclaim is not False:return "OVERCLAIM_BLOCKED"
    if p.task.op not in uda.OPS or type(p.task.cost_cents)!=int or p.task.cost_cents!=0:return "EXTERNAL_OR_COST_BLOCKED"
    if p.task.core!=uda.CORE:return "CORE_MISMATCH"
    if (p.task.project,p.task.repository,p.task.branch,p.task.commit) not in uda.bindings(derived_registry(portfolio)):return "UNRESOLVED_BINDING"
    return "CANDIDATE_FOR_INDEPENDENT_REVIEW"
def admit(p,domain_review,grant,review,s,now,portfolio,verified_dependencies):
    status=preflight(p,s,portfolio)
    if status!="CANDIDATE_FOR_INDEPENDENT_REVIEW":return status
    if not isinstance(domain_review,DomainReview) or domain_review.proposal_digest!=proposal_digest(p) or domain_review.approved is not True or type(domain_review.reviewer)!=str or not domain_review.reviewer or domain_review.reviewer==p.task.proposer:return "DOMAIN_REVIEW_REQUIRED"
    return uda.gate(p.task,grant,review,s,now,derived_registry(portfolio),verified_dependencies)
def plan(proposals,s,portfolio):
    if type(proposals)!=list or len(proposals)>64:raise ValueError("bounded proposal list required")
    if any(not isinstance(p,Proposal) or not isinstance(p.task,uda.Task) or type(p.task.id)!=str for p in proposals):raise ValueError("proposal")
    if len(set(p.task.id for p in proposals))!=len(proposals):raise ValueError("unique proposal ids")
    priorities={d["id"]:d["priority"] for d in portfolio["domains"]}
    order=sorted(proposals,key=lambda p:(priorities.get(p.domain,999),p.task.id))
    return [{"id":p.task.id,"domain":p.domain,"status":preflight(p,s,portfolio),"executed":False,"authorization_inherited":False} for p in order]
