module

public import Parafree.HmlProductBall

/-!
# Coordinates on the product pair, with the outer sphere detected by the maximum norm
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot


def asBox : C(D2 × D3,Box) where
  toFun z := ⟨(z.1.val,z.2.val),mem_closedBall_zero_iff.mpr
    (max_le (mem_closedBall_zero_iff.mp z.1.property)
      (mem_closedBall_zero_iff.mp z.2.property))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)

theorem asBox_bij : Function.Bijective asBox := by
  constructor
  · intro u v he
    have h : (u.1.val,u.2.val) = (v.1.val,v.2.val) := congrArg Subtype.val he
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  intro x
  have h : max ‖x.val.1‖ ‖x.val.2‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  exact ⟨(⟨_,mem_closedBall_zero_iff.mpr (max_le_iff.mp h).1⟩,
    ⟨_,mem_closedBall_zero_iff.mpr (max_le_iff.mp h).2⟩),rfl⟩

structure ProductChart where
  put : D2 × D3 ≃ₜ D5
  norm (z) : ‖(put z).val‖ = max ‖z.1.val‖ ‖z.2.val‖

theorem chart_exists : Nonempty ProductChart := by
  obtain ⟨e,he⟩ := box_chart
  let f := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ asBox_bij)
    asBox.continuous
  refine ⟨f.trans e.symm,fun z => ?_⟩
  have h := he (e.symm (f z))
  rw [e.apply_symm_apply] at h
  exact h.symm

def unpack : ↥(range (rim (E := EuclideanSpace ℝ (Fin 5)))) ≃ₜ Round 4 :=
  (rim_continuous.isClosedEmbedding rim_inj).isEmbedding.toHomeomorph.symm

theorem unpack_spec (z) : rim (unpack z) = z.val :=
  congrArg Subtype.val (unpack.symm_apply_apply z)

def edge {A : Type} [TopologicalSpace A] (f : C(A,D5)) (hf : ∀ a, ‖(f a).val‖ = 1) :
    C(A,Round 4) := (cmap unpack).comp
      ⟨fun a => ⟨f a,(on_rim _).mpr (hf a)⟩,f.continuous.subtype_mk _⟩

theorem edge_eq {A : Type} [TopologicalSpace A] (f : C(A,D5)) (hf) (x : A) :
    rim (edge f hf x) = f x := unpack_spec _

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

