module

public import Parafree.HmlEquations
import Lean.Elab.Tactic.Omega

/-!
# Acyclic systems contract along the lower central filtration
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {G C I : Type} [Group G]

theorem next_center {x y : Completion G} {n : ℕ} (h : proj G n x = proj G n y) :
    proj G (n+1) x * (proj G (n+1) y)⁻¹ ∈ Subgroup.center (Stage G (n+1)) := by
  rw [← map_inv,← map_mul]
  have hx : proj G n (x * y⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  exact Subgroup.mem_center_iff.mpr fun z =>
    (central_last (nil_stage _ _) (proj_mem hx (Nat.le_succ n)) z).symm.eq

theorem contraction {c : C → Completion G} {x y : I → Completion G} {n : ℕ}
    (h : ∀ i, proj G n (x i) = proj G n (y i)) {w : Word C I} (hw : exponent C I w = 1) :
    proj G (n+1) (evaluate c x w) = proj G (n+1) (evaluate c y w) := by
  rw [eval_map,eval_map]
  apply central_eval _ hw
  intro z
  rw [← eval_map,← eval_map]
  apply next_center
  rw [eval_map,eval_map,show proj G n ∘ x = proj G n ∘ y from funext h]

theorem unique {c : C → Completion G} {w : I → Word C I} (hw : Balanced w)
    {x y : I → Completion G} (hx : Solves c w x) (hy : Solves c w y) : x = y := by
  have he (n : ℕ) (i : I) : proj G n (x i) = proj G n (y i) := by
    induction n generalizing i with
    | zero => rw [proj_zero,proj_zero]
    | succ n ih =>
      rw [hx i,hy i]
      exact contraction ih (hw i)
  exact funext fun i => coord_ext fun n => he n i

theorem ac_completion (G : Type) [Group G] : IsAC (Completion G) := by
  intro C I _ c w hw
  let t : ℕ → I → Completion G := Nat.rec (motive := fun _ => I → Completion G)
    (fun _ => 1) (fun _ x i => evaluate c x (w i))
  have stay (n : ℕ) (i : I) : proj G n (t n i) = proj G n (t (n+1) i) := by
    induction n generalizing i with
    | zero => rw [proj_zero,proj_zero]
    | succ n ih => exact contraction (c := c) ih (hw i)
  have st (j k : ℕ) (h : j ≤ k) (i : I) : proj G j (t j i) = proj G j (t k i) := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      exact ih.trans (by
        simpa only [down_proj] using congrArg (down G h) (stay k i))
  let x : I → Completion G := fun i =>
    ⟨fun n => proj G n (t n i),fun j k h => (down_proj h _).trans (st j k h i).symm⟩
  have hx : Solves c w x := by
    intro i
    apply coord_ext
    intro n
    cases n with
    | zero => rw [proj_zero,proj_zero]
    | succ n =>
      exact contraction (c := c) (x := t n) (y := x) (n := n) (fun _ => rfl) (hw i)
  exact ⟨x,hx,fun _ hy => unique hw hy hx⟩

/-- Solutions are unique in every subgroup of the completion. -/
theorem sub_unique {B : Type} [Group B] {e : B →* Completion G} (he : Function.Injective e)
    {c : C → B} {w : I → Word C I} (hw : Balanced w)
    {x y : I → B} (hx : Solves c w x) (hy : Solves c w y) : x = y :=
  funext fun i => he (congrFun (unique hw (hx.map e) (hy.map e)) i)

end Parafree.Pro.Homology.Acyclic
