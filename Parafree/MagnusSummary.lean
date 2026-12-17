module

public import Parafree.MagnusResidual
public import Parafree.MagnusCentralizer
public import Parafree.Reduction
import Lean.Elab.Tactic.Omega

/-!
# Consequences of the integral Magnus filtration for all ranks
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] [Group.FG G] {r : ℕ}

theorem IsParafree.noFiniteSubgroups (h : IsParafree G r) : NoFiniteSubgroups G :=
  noFiniteSubgroups_of_residually_all_primes h.residuallyP

theorem IsParafree.noBS (h : IsParafree G r) : NoBS G :=
  noBS_of_centralizers_residual h.cyclic_centralizers h.residuallyP

theorem IsParafree.cover_of_expansions [Nontrivial G] (h : IsParafree G r)
    (hl : HasLocalExpansions G) (ht : AffineTreeTheorem.{u}) (p : ℕ) (hp : p.Prime) :
    HasFreeKernelCover G p := by
  obtain ⟨D,hD,ρ,hloc,hexp⟩ := hl p hp
  exact h.hasFreeKernelCover_of_localization hp h.cyclic_centralizers h.residuallyP hloc hexp
    (fun _ _ _ => ht _ p hp)

theorem IsParafree.conclusion_of_expansions (h : IsParafree G r)
    (hl : HasLocalExpansions G) (ht : AffineTreeTheorem.{u})
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Conclusion G :=
  h.conclusion_of_localization h.cyclic_centralizers h.residuallyP hl ht hm hs

end Parafree
