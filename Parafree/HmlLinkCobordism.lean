module

public import Parafree.HmlStallingsRelative
public import Parafree.HmlSublink
public import Parafree.HmlLinkClass

/-!
# Peripheral comparison in Theorem F(i), §9.1

The input consists of maps on groups and their integral homology.
It does not assert the geometric realization of a concordance.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory Revised

variable {G B : Type} [Group G] [Group B]

theorem residual_iff_of_stages {j : G →* B} (hj : Stages j) (x : G) :
    x ∈ Revised.residual G ↔ j x ∈ Revised.residual B := by
  simp only [Revised.residual,Subgroup.mem_iInf]
  constructor
  · exact fun hx n => lower_map j n (hx n)
  intro hx n
  apply quot_eq_one.mp
  apply (hj n).1
  rw [onStage_quot,quot_eq_one.mpr (hx n),map_one]

theorem residual_conjugate {x y : G} (h : ∃ g, x = g*y*g⁻¹) :
    x ∈ Revised.residual G ↔ y ∈ Revised.residual G := by
  obtain ⟨g,rfl⟩ := h
  constructor
  · intro hx
    have he := (inferInstance : (Revised.residual G).Normal).conj_mem _ hx g⁻¹
    rw [show g⁻¹ * (g*y*g⁻¹) * (g⁻¹)⁻¹ = y by group] at he
    exact he
  · exact fun hy => (inferInstance : (Revised.residual G).Normal).conj_mem _ hy g

namespace Diagram

variable {α β : Type} [LinearOrder α] [Finite α] [LinearOrder β] [Finite β]
    (D : Diagram α) (E : Diagram β)

/-- Both inclusions are 2-connected on group homology. Paths to the
components need not give the same basing of their longitudes. -/
structure PeripheralComparison (B : Type) [Group B] where
  component : α ≃ β
  left : D.presentation.GroupOf →* B
  right : E.presentation.GroupOf →* B
  left_one : IsIso (inducedH left 1)
  left_two : Epi (inducedH left 2)
  right_one : IsIso (inducedH right 1)
  right_two : Epi (inducedH right 2)
  peripheral (i : α) : ∃ g : B,
    left (D.presentation.m (FreeGroup.of i)) =
      g * right (E.presentation.m (FreeGroup.of (component i))) * g⁻¹ ∧
    left (D.presentation.longitude i) =
    g * right (E.presentation.longitude (component i)) * g⁻¹

variable {D E}

/-- The direction needed for the converse only needs homological control
of the map out of D. The map out of E is arbitrary. -/
theorem pull_vanishing (j : D.presentation.GroupOf →* B)
    (k : E.presentation.GroupOf →* B) (h₁ : IsIso (inducedH j 1)) (h₂ : Epi (inducedH j 2))
    (e : α → β) (hl : ∀ i, ∃ g : B, j (D.presentation.longitude i) =
      g * k (E.presentation.longitude (e i)) * g⁻¹)
    (h : E.presentation.Vanishing) : D.presentation.Vanishing := by
  apply D.presentation.vanishing_iff.mpr
  intro i
  apply (residual_iff_of_stages (Stallings.compare_epi j h₁ h₂) _).mpr
  apply (residual_conjugate (hl i)).mpr
  exact Subgroup.mem_iInf.mpr fun n => lower_map k n (E.presentation.trivial_longitude h (e i) n)

theorem PeripheralComparison.invariant (C : D.PeripheralComparison E B) :
    D.presentation.Vanishing ↔ E.presentation.Vanishing := by
  rw [D.presentation.vanishing_iff,E.presentation.vanishing_iff]
  have iffAt (i : α) : D.presentation.longitude i ∈ Revised.residual D.presentation.GroupOf ↔
      E.presentation.longitude (C.component i) ∈ Revised.residual E.presentation.GroupOf :=
    (residual_iff_of_stages (Stallings.compare_epi C.left C.left_one C.left_two) _).trans
      ((residual_conjugate (show ∃ g : B, C.left (D.presentation.longitude i) =
          g * C.right (E.presentation.longitude (C.component i)) * g⁻¹ from
          (C.peripheral i).imp fun _ h => h.2)).trans
        (residual_iff_of_stages (Stallings.compare_epi C.right C.right_one C.right_two) _).symm)
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := C.component.surjective j
    exact (iffAt i).mp (h i)
  exact fun h i => (iffAt i).mpr (h _)

variable {m : ℕ}

/-- Data obtained from a peripheral comparison to a sublink. -/
def BoundaryComparison (D : Diagram (Fin m)) : Prop :=
  ∃ (r : ℕ) (J : Diagram (Fin r)) (P : Fin r → Prop) (_ : DecidablePred P),
    J.HomologyBoundary ∧ ∃ (B : Type) (_ : Group B),
      Nonempty (D.PeripheralComparison (J.sublink P) B)

theorem of_boundary_comparison {D : Diagram (Fin m)} (h : D.BoundaryComparison) :
    D.presentation.Vanishing := by
  obtain ⟨r,J,P,dec,hJ,B,g,⟨C⟩⟩ := h
  exact C.invariant.mpr (J.sublink_vanishing P (J.boundary_vanishing hJ))

/-- The obstruction and decision procedure for a peripheral comparison.
No concordance theorem is a hypothesis of this result. -/
theorem comparison_consequences {D : Diagram (Fin m)} (h : D.BoundaryComparison) :
    D.decideMilnor = true ∧ ∃ hv : D.presentation.Vanishing,
      D.presentation.universalClass hv = 0 := by
  have hv := of_boundary_comparison h
  exact ⟨D.decideMilnor_spec.mpr hv,hv,D.universal_orr hv⟩

end Diagram
end Parafree.Pro.Homology.Orr

end
