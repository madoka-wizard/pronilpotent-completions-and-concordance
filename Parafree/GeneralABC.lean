module

public import Parafree.CoverStructure
import Lean.Elab.Tactic.Omega

/-!
# The parafree theorem, conclusions A–C, and the separated covers
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] {r : ℕ}

theorem freeKernelCoverTheorem : FreeKernelCoverTheorem.{u} :=
  fun _ _ _ _ _ _ h hp => h.free_kernel_cover hp

theorem IsParafree.theorem_and_ABC [Group.FG G] (h : IsParafree G r) :
    (Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p) ∧
    IntegralHomologyVanishes G ∧ IntegralCohomologicalDimensionFormula G ∧ Coherent G :=
  ⟨fun _ _ hp => h.free_kernel_cover hp,h.homology_vanishes,h.cohomological_dimension,
    h.coherent⟩

end Parafree
