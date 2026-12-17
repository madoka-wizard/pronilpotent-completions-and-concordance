module

public import Parafree.PowerBalance
import Lean.Elab.Tactic.Omega

/-!
# A finite set of kernel elements generating under conjugation
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {χ : G →* Multiplicative ℤ} {s : Splitting χ} {U : Subgroup χ.ker}
    {X : Type u} [Group X] {f : χ.ker → X} {a d : X} {m : ℕ} {Y : Finset χ.ker}
    {D₀ : Subgroup χ.ker}

def Seed (s : Splitting χ) (U : Subgroup χ.ker) : Prop :=
  ∀ J : Subgroup χ.ker, (∀ b ∈ U, ∀ n : ℤ, (action s ^ n) b ∈ J) → J = ⊤

theorem action_zpow (s : Splitting χ) (n : ℤ) (b : χ.ker) :
    (action s ^ n) b = MulAut.conjNormal (s.t ^ n) b := by
  unfold action
  rw [← map_zpow]

theorem seed_fg [Group.FG G] (s : Splitting χ) :
    ∃ D₀ : Subgroup χ.ker, D₀.FG ∧ Seed s D₀ := by
  obtain ⟨S,hS⟩ := (Group.fg_def.mp (inferInstance : Group.FG G))
  let D₀ := Subgroup.closure (s.part '' (S : Set G))
  refine ⟨D₀,(Subgroup.fg_iff _).mpr ⟨_,rfl,S.finite_toSet.image _⟩,?_⟩
  intro J hj
  let C (x : G) := ∀ n : ℤ, (action s ^ n) (s.part x) ∈ J
  have shift (x y : G) (n : ℤ) :
      (action s ^ n) (s.part (x*y)) =
        (action s ^ n) (s.part x) * (action s ^ (n + (χ x).toAdd)) (s.part y) := by
    rw [s.part_mul,map_mul,zpow_add,MulAut.mul_apply,action_zpow s (χ x).toAdd]
  let R : Subgroup G :=
    { carrier := {x | C x}
      one_mem' := fun n => by rw [s.part_one,map_one];exact J.one_mem
      mul_mem' := by
        intro x y hx hy n
        rw [shift]
        exact J.mul_mem (hx _) (hy _)
      inv_mem' := by
        intro x hx n
        have h := shift x⁻¹ x n
        rw [inv_mul_cancel,s.part_one,map_one] at h
        rw [eq_inv_of_mul_eq_one_left h.symm]
        exact J.inv_mem (hx _) }
  have ht : (⊤ : Subgroup G) ≤ R := by
    rw [← hS]
    exact (Subgroup.closure_le _).mpr fun x hx => hj _ (Subgroup.subset_closure ⟨x,hx,rfl⟩)
  apply top_unique
  intro x _
  have hx : C x.val := ht (Subgroup.mem_top _)
  have he := hx 0
  rw [zpow_zero,s.part_kernel] at he
  exact he

theorem Seed.mono (h : Seed s D₀) (hD : D₀ ≤ U) : Seed s U :=
  fun _ hj => h _ (fun b hb => hj b (hD hb))

end Parafree.Coherence
