module

public import Parafree.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Parafree.Linear
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

open CategoryTheory

@[expose] public section

namespace Parafree

universe u

/-- The parafree case of Theorem B(i), expressed as a proposition. -/
def FreeKernelCoverTheorem : Prop :=
  ∀ (G : Type u) [Group G] [Group.FG G] [Nontrivial G] (r p : ℕ),
    IsParafree G r → p.Prime → HasFreeKernelCover G p

section Consequences

variable (G : Type u) [Group G]

/-- Consequence A. Mathlib's group homology puts the coefficient ring and the
group in the same universe, so the integers are lifted to the universe of G. -/
def IntegralHomologyVanishes : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    Limits.IsZero (groupHomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) j)

/-- Consequence B. Integral representations of `G` are equivalent to
modules over the integral group ring. As for homology, we work in the
universe of the group to include free modules on arbitrary subsets of G. -/
noncomputable def IntegralCohomologicalDimensionFormula : Prop :=
  let d := projectiveDimension (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ))
  (Subsingleton G → d = 0) ∧
    (Nontrivial G → IsFreeGroup G → d = 1) ∧
    (¬ IsFreeGroup G → d = 2)

/-- Consequence C. -/
def Coherent : Prop :=
  ∀ L : Subgroup G, L.FG → Group.IsFinitelyPresented L

end Consequences

end Parafree
