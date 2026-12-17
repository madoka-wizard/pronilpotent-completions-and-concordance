module

public import Parafree.ProFiltration
import Lean.Elab.Tactic.Omega

/-!
# Cofinality among the finite p-tests of the ambient completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

variable {e : G →* P α}

def steps (e : G →* P α) (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => testsAt e p p (steps e p i)

def cores (e : G →* P α) (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => coresAt e p (steps e p i)

instance steps_normal (e : G →* P α) (p i : ℕ) : (steps e p i).Normal := by
  induction i with
  | zero => rw [steps];infer_instance
  | succ i ih => rw [steps];exact tests_normal _ _ _ _

instance cores_normal' (e : G →* P α) (p i : ℕ) : (cores e p i).Normal := by
  cases i with
  | zero => rw [cores];infer_instance
  | succ i => rw [cores];infer_instance

theorem steps_desc (e : G →* P α) (p : ℕ) : Antitone (steps e p) :=
  antitone_nat_of_succ_le fun i => testsAt_le _ _ _ _

theorem cores_desc (e : G →* P α) (p : ℕ) : Antitone (cores e p) := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero => exact le_top
  | succ i => exact coresAt_mono _ _ (testsAt_le _ _ _ _)

theorem cores_le (e : G →* P α) (p i : ℕ) : cores e p i ≤ steps e p i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact coresAt_le _ _ _

theorem open_steps [Group.FG G] (e : G →* P α) (hp : p.Prime) (i : ℕ) :
    OpenAt p e (steps e p i) := by
  induction i with
  | zero => exact open_top _ _
  | succ i ih =>
    let _ := NeZero.mk hp.ne_zero
    exact ih.tests

theorem closed_cores [Group.FG G] (e : G →* P α) (hp : p.Prime) (i : ℕ) :
    ClosedAt p e (cores e p i) := by
  cases i with
  | zero => exact (open_top _ _).closed
  | succ i => exact (open_steps e hp i).cores hp

theorem Small.in_series {f : G →* B} (h : Small p e f) (i : ℕ) :
    steps e p i ≤ (pSeries B p i).comap f := by
  induction i with
  | zero => intro _ _;exact Subgroup.mem_top _
  | succ i ih =>
    let U := steps e p i
    let V := pSeries B p i
    let t : U →* V := (f.comp U.subtype).codRestrict V (fun y => ih y.property)
    have ht : Small p (e.comp U.subtype) t := (h.pre U.subtype).restrict _
    intro x hx
    have hu : x ∈ U := testsAt_le _ _ _ _ hx
    exact mem_pStep.mpr ⟨ih hu,fun φ => (mem_testsAt hu).mp hx _ (ht.comp φ)⟩

theorem OpenAt.cofinal {H : Subgroup G} (hp : p.Prime) (h : OpenAt p e H) :
    ∃ i, steps e p i ≤ H := by
  obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := h
  obtain ⟨i,hi⟩ := pSeries_terminates hp hR
  refine ⟨i,fun x hx => hk ?_⟩
  have he := (small_test hR hq e).in_series i hx
  rw [hi] at he
  exact he

theorem steps_sep (he : Function.Injective e) (hp : p.Prime) (x : G) (hx : x ≠ 1) :
    ∃ i, x ∉ steps e p i := by
  obtain ⟨R,hr,hf,hR,q,hq,hx'⟩ := small_residual he hp hx
  obtain ⟨i,hi⟩ := hq.openAt.cofinal hp
  exact ⟨i,fun h => hx' (hi h)⟩

end Parafree.Pro
