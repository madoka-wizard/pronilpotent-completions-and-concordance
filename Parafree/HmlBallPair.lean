module

public import Parafree.HmlRadialExtension

/-!
# Removing the choice of boundary parametrization from recognition of the ball pair
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]

namespace Filling

variable (F : Filling L X)


/-- The outer sphere is required as a set. No agreement with the given
link or the attaching parametrizations is required of this homeomorphism. -/
def BallPair : Prop :=
  ∃ h : F.Total ≃ₜ D5, h '' range F.boundary = range (rim (E := EuclideanSpace ℝ (Fin 5)))

theorem align (hp : F.BallPair) : ∃ g : F.Total ≃ₜ D5, ∀ z : Round 4,
    g (F.boundary z) = rim z := by
  obtain ⟨h,he⟩ := hp
  have hr : IsEmbedding (rim (E := EuclideanSpace ℝ (Fin 5))) :=
    (rim_continuous.isClosedEmbedding rim_inj).isEmbedding
  let a := (h.isEmbedding.comp F.boundary_closed.isEmbedding).toHomeomorph
  rw [← range_comp] at he
  let e : Round 4 ≃ₜ Round 4 := (a.trans (Homeomorph.setCongr he)).trans hr.toHomeomorph.symm
  have hv (x : Round 4) : rim (e x) = h (F.boundary x) := by
    exact congrArg Subtype.val (hr.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr he (a x)))
  obtain ⟨k,hk⟩ := extend_sphere e.symm
  refine ⟨h.trans k,fun x => ?_⟩
  rw [Homeomorph.trans_apply,← hv,hk,e.symm_apply_apply]

theorem detect_boundary {g : F.Total ≃ₜ D5} (h : ∀ z : Round 4, g (F.boundary z) = rim z)
    (y : F.Total) : ‖(g y).val‖ = 1 ↔ y ∈ range F.boundary := by
  rw [← on_rim]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,g.injective ((h x).trans hx)⟩
  rintro ⟨x,rfl⟩
  exact ⟨x,(h _).symm⟩

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

