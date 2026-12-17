module

public import Parafree.CayleyUpper
public import Parafree.GeneralABCD
import Lean.Elab.Tactic.Omega

/-!
# Consequence D in the metric definition using all vertex geodesics
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] {r : ℕ}

/-- With a finite generating family chosen, every geodesic triangle is uniformly slim.
The radius and the family may depend on the group. -/
def HasThinTriangles (G : Type u) [Group G] : Prop :=
  ∃ (α : Type u) (_ : Finite α) (C : Dehn.Cayley G α) (δ : ℕ), C.ThinTriangles δ

theorem WordHyperbolic.thin_triangles (h : WordHyperbolic G) : HasThinTriangles G := by
  obtain ⟨α,hα,⟨P⟩⟩ := h
  obtain ⟨δ,hδ⟩ := Dehn.Cayley.thin_of_presentation P
  exact ⟨α,hα,P.cayley,δ,hδ⟩

theorem IsParafree.subgroup_thin_triangles [Group.FG G] (h : IsParafree G r)
    (L : Subgroup G) (hL : L.FG) : HasThinTriangles L :=
  (h.locally_hyperbolic L hL).thin_triangles

end Parafree
