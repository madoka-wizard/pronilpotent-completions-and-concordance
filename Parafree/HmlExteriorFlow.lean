module

public import Parafree.HmlExteriorRadii

/-!
# A deformation to the same solid torus on both sides of the inclusion
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot

namespace ProductChart

variable (C : ProductChart)


theorem initial (z : D5) : C.flow (0,z) = z := by
  obtain ⟨p,rfl⟩ := C.put.surjective z
  rw [C.flow_put,Radial.at_start]

theorem final_core (z : D5) (h : 1/2 ≤ C.size z) : C.flow (1,z) ∈ range C.core := by
  obtain ⟨p,rfl⟩ := C.put.surjective z
  rw [C.size_put] at h
  rw [C.core_range,C.flow_put,C.size_put]
  exact Radial.expand_end _ h

theorem increasing (t : I) (z : D5) : C.size z ≤ C.size (C.flow (t,z)) := by
  obtain ⟨p,rfl⟩ := C.put.surjective z
  rw [C.flow_put,C.size_put,C.size_put]
  change ‖p.1.val‖ ≤ ‖Radial.scale p.1 t • p.1.val‖
  rw [Radial.scale_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (Radial.scale_bounds _ _).1

theorem boundary_flow (t : I) (z : D5) (hz : ‖z.val‖ = 1) :
    ‖(C.flow (t,z)).val‖ = 1 := by
  obtain ⟨p,rfl⟩ := C.put.surjective z
  rw [C.norm] at hz
  rw [C.flow_put,C.norm]
  apply le_antisymm
  · exact max_le (mem_closedBall_zero_iff.mp (Radial.expand p.1 t).property)
      (mem_closedBall_zero_iff.mp p.2.property)
  have h := C.increasing t (C.put p)
  rw [C.flow_put,C.size_put,C.size_put] at h
  exact hz.ge.trans (max_le_max h le_rfl)

variable {X : Type} [TopologicalSpace X]

theorem transfer_core (b : C(X,D5)) (hb : IsEmbedding b)
    (h : ∀ z, 1/2 ≤ C.size (b z)) (stay : ∀ z t, C.flow (t,b z) ∈ range b)
    (lift : ∀ y, C.core y ∈ range b) :
    ∃ s : C(Core,X), b.comp s = C.core ∧
      ∀ o, Function.Bijective (FundamentalGroup.map s o) := by
  let e := hb.toHomeomorph
  let s : C(Core,X) := (cmap e.symm).comp
    ⟨fun y => ⟨_,lift y⟩,C.core.continuous.subtype_mk _⟩
  have he (y : Core) : b (s y) = C.core y :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_,lift y⟩)
  have hi : IsEmbedding s := IsEmbedding.of_comp s.continuous b.continuous (by
    rw [show (⇑b ∘ s) = C.core from funext he]
    exact C.core_embedding)
  let H : C(I × X,X) := (cmap e.symm).comp
    ⟨fun z => ⟨_,stay z.2 z.1⟩,(C.flow.continuous.comp
      (continuous_fst.prodMk (b.continuous.comp continuous_snd))).subtype_mk _⟩
  have hh (t z) : b (H (t,z)) = C.flow (t,b z) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_,stay z t⟩)
  refine ⟨s,ContinuousMap.ext he,fun o => relative_bijective s hi o H
    (fun x => hb.injective ((hh _ _).trans (C.initial _))) (fun x => ?_) (fun y t => ?_)⟩
  · obtain ⟨y,hy⟩ := C.final_core _ (h x)
    exact ⟨y,hb.injective ((he y).trans (hy.trans (hh _ _).symm))⟩
  apply hb.injective
  rw [hh,he,C.fixed]

end ProductChart

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

