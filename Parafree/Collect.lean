module

public import Parafree.CommutatorWeights
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Lean.Elab.Tactic.Omega

/-!
# Collecting a single generator modulo a nilpotent term

Conjugating a subgroup into itself suffices for normalization when
the subgroup contains a term of the lower central series.
-/

@[expose] public section

namespace Parafree.Magnus

universe u

open scoped commutatorElement Pointwise

variable {G : Type u} [Group G] {U : Subgroup G} {N : ℕ} {x : G}

theorem mem_normalizer_of_nilpotent (hn : lowerCentral G N ≤ U)
    (hx : ∀ y ∈ U, MulAut.conj x y ∈ U) : x ∈ Subgroup.normalizer U := by
  have inv (k i : ℕ) (hki : N ≤ k+i) (y : G) (hy : y ∈ lowerCentral G i)
      (hm : MulAut.conj x y ∈ U) : y ∈ U := by
    induction k generalizing i y with
    | zero =>
      exact hn (Subgroup.lowerCentralSeries_antitone ⊤ (by omega : N ≤ i) hy)
    | succ k ih =>
      have hc : ⁅x,y⁆ ∈ lowerCentral G (i+1) := by
        rw [lowerCentral, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hy
      have hmc : MulAut.conj x ⁅x,y⁆ ∈ U := by
        rw [map_commutatorElement, show MulAut.conj x x = x by simp]
        have e := hx _ hm
        rw [conj_eq_commutatorElement_mul] at e
        exact (U.mul_mem_cancel_right hm).mp e
      have hc' := ih (i+1) (by omega) _ hc hmc
      rw [conj_eq_commutatorElement_mul] at hm
      exact (U.mul_mem_cancel_left hc').mp hm
  exact Subgroup.mem_normalizer_iff.mpr fun y => ⟨hx y,
    inv N 0 (by omega) y (Subgroup.mem_top y)⟩

theorem collect (hn : lowerCentral G N ≤ U) (hx : ∀ y ∈ U, MulAut.conj x y ∈ U)
    {g : G} (hg : g ∈ Subgroup.closure ({x} : Set G) ⊔ U) :
    ∃ (k : ℤ) (y : G), y ∈ U ∧ g = x ^ k * y := by
  have hle : Subgroup.closure ({x} : Set G) ≤ Subgroup.normalizer U :=
    (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
      (mem_normalizer_of_nilpotent hn hx))
  change g ∈ (↑(Subgroup.closure ({x} : Set G) ⊔ U) : Set G) at hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hle] at hg
  obtain ⟨a,ha,y,hy,he⟩ := hg
  obtain ⟨k,rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  exact ⟨k,y,hy,he.symm⟩

end Parafree.Magnus
