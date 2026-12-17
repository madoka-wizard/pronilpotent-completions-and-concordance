module

public import Parafree.GeneralABC
public import Parafree.SplitHyperbolic
import Lean.Elab.Tactic.Omega

/-!
# The parafree theorem, conclusions A–D and reduction to compact specialness
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] {r : ℕ}

/-- Consequence D. -/
theorem IsParafree.locally_hyperbolic [Group.FG G] (h : IsParafree G r) :
    LocallyHyperbolic G := h.hyperbolic_of_split (fun _ _ P => P.hyperbolic)

theorem IsParafree.theorem_and_ABCD [Group.FG G] (h : IsParafree G r) :
    (Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p) ∧
    IntegralHomologyVanishes G ∧ IntegralCohomologicalDimensionFormula G ∧
    Coherent G ∧ LocallyHyperbolic G :=
  ⟨fun _ _ hp => h.free_kernel_cover hp,h.homology_vanishes,h.cohomological_dimension,
    h.coherent,h.locally_hyperbolic⟩

theorem IsParafree.conclusion_of_special [Group.FG G] (h : IsParafree G r)
    (hs : VirtuallyCompactSpecial G) : Conclusion G :=
  ⟨⟨h.homology_vanishes,h.cohomological_dimension,h.coherent,h.locally_hyperbolic,
    hs,hs.integrallyLinear⟩,fun _ _ hp => h.free_kernel_cover hp⟩

theorem IsParafree.conclusion_of_split_special [Group.FG G] (h : IsParafree G r)
    (hs : ∀ (L : Type u) [Group L], Coherence.SplitHNN L → VirtuallyCompactSpecial L) :
    Conclusion G := h.conclusion_of_special (h.special_of_split hs)

end Parafree
