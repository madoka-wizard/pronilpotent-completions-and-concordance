module

public import Parafree.KernelAction
public import Parafree.AffineConclusion
import Lean.Elab.Tactic.Omega

/-!
# The free-kernel theorem and the integral conclusions
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] [Group.FG G] {r p : ℕ}

open Fractions

/-- The main theorem. The rank need not be at least two. -/
theorem IsParafree.free_kernel_cover [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) : HasFreeKernelCover G p := by
  obtain ⟨T,ht,_⟩ := tower_exists h hp (h.residuallyP p hp)
  let U := T.canonical hp
  obtain ⟨A⟩ := T.family hp h ht U
  obtain ⟨m,L,⟨R⟩⟩ := prepare (T.system hp U) A
  refine ⟨T.H m,T.open_normal _,?_,L.W.char,L.W.surjective L.onto,R.free_kernel h⟩
  rw [ht]
  exact h.series_index hp m

theorem IsParafree.integral_conclusions (h : IsParafree G r) :
    IntegralHomologyVanishes G ∧ IntegralCohomologicalDimensionFormula G := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hG.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact ⟨homology_free G,dimension_free G⟩
  have h₂ := h.free_kernel_cover Nat.prime_two
  have h₃ := h.free_kernel_cover Nat.prime_three
  exact ⟨h.homology_of_two_covers h₂ h₃,h.cd_of_covers h₂ h₃⟩

/-- Consequence A. -/
theorem IsParafree.homology_vanishes (h : IsParafree G r) :
    IntegralHomologyVanishes G := h.integral_conclusions.1

/-- Consequence B. -/
theorem IsParafree.cohomological_dimension (h : IsParafree G r) :
    IntegralCohomologicalDimensionFormula G := h.integral_conclusions.2

theorem IsParafree.conclusion_of_geometry (h : IsParafree G r)
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Conclusion G :=
  h.conclusion_of_all_covers (fun _ _ hp => h.free_kernel_cover hp) hm hs

end Parafree
