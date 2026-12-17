module

public import Parafree.GeneralABCDE
public import Parafree.ThinTriangles
public import Parafree.CubeSpecial
import Lean.Elab.Tactic.Omega

/-!
# The parafree theorem with vertex triangles and edge homotopy classes
-/

@[expose] public section

namespace Parafree

open Special

universe u

variable {G : Type u} [Group G] {r : ℕ}

/-- D uses all geodesic triangles in a Cayley graph for each finitely generated
subgroup. E uses a finite cubical model with all corners and a based loop group. -/
theorem IsParafree.explicit_ABCDE [Group.FG G] (h : IsParafree G r) :
    (Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p) ∧
    IntegralHomologyVanishes G ∧ IntegralCohomologicalDimensionFormula G ∧
    Coherent G ∧ (∀ L : Subgroup G, L.FG → HasThinTriangles L) ∧
    (∃ H : Subgroup G, H.FiniteIndex ∧ HasFiniteSpecialComplex H) ∧
    (∃ (N : ℕ) (f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ), Function.Injective f) := by
  have H := h.conclusion
  exact ⟨H.cover,H.A,H.B,H.C,h.subgroup_thin_triangles,H.E_special.finite_complex,H.E_linear⟩

end Parafree
