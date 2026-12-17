module

public import Parafree.HmlRankSize
import Lean.Elab.Tactic.Omega

/-!
# From freeness to a basis of the prescribed cardinality
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.Branches

open Family Lamp Surface
open scoped commutatorElement

variable {k α : Type} [Field k]

open Cardinal Simultaneous

/-- For an uncountable free abelian group its cardinality is the size of
any integral basis. We keep the freeness hypothesis explicit here. -/
theorem basis_of_size {A I : Type} [AddCommGroup A] [Module ℤ A] [Module.Free ℤ A]
    (hi : ℵ₀ < #I) (hs : #A = #I) : Nonempty (A ≃ₗ[ℤ] (I →₀ ℤ)) := by
  let J := Module.Free.ChooseBasisIndex ℤ A
  let v : A ≃ₗ[ℤ] (J →₀ ℤ) := (Module.Free.chooseBasis ℤ A).repr
  have he : #(J →₀ ℤ) = #I := (mk_congr v.toEquiv).symm.trans hs
  have hu : #I ≤ max #J ℵ₀ :=
    he.ge.trans (finsupp_bound (le_max_left _ _) (mk_int.le.trans (le_max_right _ _)))
  have hj : #I ≤ #J := (le_max_iff.mp hu).resolve_right hi.not_ge
  have hj' : #J ≤ #I := by
    let r : J → (J →₀ ℤ) := fun j => Finsupp.single j 1
    have hr : Function.Injective r := by
      intro i j h
      by_contra hn
      have hh := DFunLike.congr_fun h i
      simp only [r,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hn] at hh
      exact one_ne_zero hh
    exact (mk_le_of_injective hr).trans he.le
  obtain ⟨e⟩ := Cardinal.eq.mp (le_antisymm hj' hj)
  exact ⟨v.trans (Finsupp.domLCongr e)⟩

theorem rank_of_free (α : Type) [Nontrivial α] [Module.Free ℤ (second ℤ (P α))] :
    Nonempty (second ℤ (P α) ≃ₗ[ℤ] ((ℕ → α) →₀ ℤ)) :=
  basis_of_size (lt_of_lt_of_le uncountable (power_bound α)) (size α).1

theorem rank_of_free_finite (α : Type) [Nontrivial α] [Finite α]
    [Module.Free ℤ (second ℤ (P α))] :
    Nonempty (second ℤ (P α) ≃ₗ[ℤ] (Bits →₀ ℤ)) :=
  basis_of_size uncountable ((size α).1.trans
    (le_antisymm (countable_bound α) (power_bound α)))

end Parafree.Pro.Homology.Revised.Branches
