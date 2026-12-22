import HAIT
import SAIT
namespace APR

def phase : SAIT.Phase → DOmega.Status
  | .idle => .idle | .pending => .pending | .done => .done | .cancelled => .cancelled

def principal : SAIT.Principal → DOmega.Principal
  | .human => .human | .assistant => .assistant | .unknown => .unknown

def project (s : SAIT.State n) (i : Fin n) : DOmega.State 1 :=
  ⟨(s.cell i).consent, s.stopped, fun _ => phase (s.cell i).phase⟩

def translate (i : Fin n) : SAIT.Action n → Option (DOmega.Action 1)
  | .stop => some .stop
  | .local j op => if i = j then some (match op with
      | .grant => .grant | .revoke => .revoke | .begin => .begin 0 | .commit => .commit 0)
    else none

def advance (s : DOmega.State 1) (p : DOmega.Principal) : Option (DOmega.Action 1) → DOmega.State 1
  | none => s
  | some a => DOmega.hstep s p a

theorem initial_project (i : Fin n) : project (SAIT.initial n) i = DOmega.initial 1 := by rfl

theorem stutter (s : DOmega.State 1) (p : DOmega.Principal) : advance s p none = s := by rfl

theorem other_task (s : SAIT.State n) (p : SAIT.Principal) (i j : Fin n) (op : SAIT.Op) (h : i ≠ j) :
    project (SAIT.step s p (.local j op)) i = project s i := by
  have hc := SAIT.isolation s p j i op h
  have hz : (SAIT.step s p (.local j op)).stopped = s.stopped := by
    unfold SAIT.step
    split <;> rfl
  simp [project, hc, hz]

private theorem finOneZero (k : Fin 1) : k = 0 := by
  apply Fin.ext
  have h := k.isLt
  change k.val = 0
  omega

#print axioms finOneZero

theorem single_step (s : SAIT.State n) (p : SAIT.Principal) (a : SAIT.Action n) (i : Fin n) :
    project (SAIT.step s p a) i = advance (project s i) (principal p) (translate i a) := by
  cases a with
  | stop =>
    cases hz : s.stopped <;> cases p <;> cases ht : (s.cell i).phase <;>
      simp [project, advance, translate, principal, SAIT.step, SAIT.permit, SAIT.clear,
        DOmega.hstep, DOmega.permit, DOmega.step, DOmega.cancel, phase, hz, ht]
  | «local» j op =>
    by_cases h : i = j
    · subst j
      cases hz : s.stopped <;> cases hc : (s.cell i).consent <;>
        cases ht : (s.cell i).phase <;> cases p <;> cases op <;>
        simp [project, advance, translate, principal, SAIT.step, SAIT.permit, SAIT.localStep,
          SAIT.clear, DOmega.hstep, DOmega.permit, DOmega.step, DOmega.cancel, phase, hz, hc, ht]
      all_goals congr 1 <;> funext k <;> have hk : k = (0 : Fin 1) := finOneZero k <;> simp [hk]
    · rw [other_task s p i j op h]
      simp [translate, h, advance]

def mapped (i : Fin n) (xs : List (SAIT.Principal × SAIT.Action n)) : List (DOmega.Principal × Option (DOmega.Action 1)) :=
  xs.map (fun (p,a) => (principal p, translate i a))

def run (s : DOmega.State 1) : List (DOmega.Principal × Option (DOmega.Action 1)) → DOmega.State 1
  | [] => s
  | (p,a)::rest => run (advance s p a) rest

theorem sequence (s : SAIT.State n) (i : Fin n) (xs : List (SAIT.Principal × SAIT.Action n)) :
    project (SAIT.run s xs) i = run (project s i) (mapped i xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨p,a⟩
    simp only [SAIT.run, mapped, List.map_cons, run]
    rw [ih, single_step]
    rfl

#print axioms initial_project
#print axioms stutter
#print axioms other_task
#print axioms single_step
#print axioms sequence
end APR
