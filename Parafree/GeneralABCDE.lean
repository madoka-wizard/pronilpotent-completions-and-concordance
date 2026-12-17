module

public import Parafree.TwinUniversal
import Lean.Elab.Tactic.Omega

/-!
# Finitely generated parafree groups, the theorem and consequences A–E
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] [Group.FG G] {r : ℕ}

/-- The theorem and all consequences, without a restriction on rank. -/
theorem IsParafree.conclusion (h : IsParafree G r) : Conclusion G :=
  h.conclusion_of_twin_special (fun _ _ T => T.special)

/-- The first assertion of consequence E. -/
theorem IsParafree.virtually_compact_special (h : IsParafree G r) :
    VirtuallyCompactSpecial G := h.conclusion.E_special

/-- The second assertion of consequence E. -/
theorem IsParafree.integrally_linear (h : IsParafree G r) :
    IntegrallyLinear G := h.conclusion.E_linear

/-- The same result with the six assertions and their hypotheses displayed. -/
theorem IsParafree.theorem_and_ABCDE (h : IsParafree G r) :
    (Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p) ∧
    IntegralHomologyVanishes G ∧ IntegralCohomologicalDimensionFormula G ∧
    Coherent G ∧ LocallyHyperbolic G ∧ VirtuallyCompactSpecial G ∧
    IntegrallyLinear G := by
  have H := h.conclusion
  exact ⟨H.cover,H.A,H.B,H.C,H.D,H.E_special,H.E_linear⟩

end Parafree
