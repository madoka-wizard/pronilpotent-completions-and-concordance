module

public import Parafree.HmlAmbientSimple

/-!
# Extending a boundary homeomorphism to the closed five-ball by coning
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


def cone : C(I × Round 4,D5) where
  toFun z := ⟨z.1.val • z.2.val,by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg z.1.property.1,skin_norm,mul_one]
    exact z.1.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)

theorem cone_norm (z : I × Round 4) : ‖(cone z).val‖ = z.1.val := by
  change ‖z.1.val • z.2.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg z.1.property.1,skin_norm,mul_one]

theorem cone_edge (u : Round 4) : cone (1,u) = rim u := by
  apply Subtype.ext
  exact one_smul ℝ u.val

theorem cone_onto : Function.Surjective cone := by
  intro z
  by_cases hz : z.val = 0
  · have := round_path 3
    obtain ⟨u⟩ := (inferInstance : Nonempty (Round 4))
    refine ⟨(0,u),Subtype.ext ?_⟩
    exact (zero_smul ℝ u.val).trans hz.symm
  have h := norm_ne_zero_iff.mpr hz
  let u : Round 4 := ⟨‖z.val‖⁻¹ • z.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h])⟩
  exact ⟨(⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩,u),
    Subtype.ext (smul_inv_smul₀ h _)⟩

theorem compatible_cone (e : Round 4 ≃ₜ Round 4) (a b : I × Round 4) (h : cone a = cone b) :
    cone (a.1,e a.2) = cone (b.1,e b.2) := by
  have ht : a.1.val = b.1.val := (cone_norm a).symm.trans (h ▸ cone_norm b)
  by_cases hz : b.1.val = 0
  · apply Subtype.ext
    change a.1.val • (e a.2).val = b.1.val • (e b.2).val
    rw [ht,hz,zero_smul,zero_smul]
  have he : a.1.val • a.2.val = b.1.val • b.2.val := congrArg Subtype.val h
  rw [ht] at he
  have hv : a.2 = b.2 := Subtype.ext (smul_right_injective _ hz he)
  rw [hv,show a.1 = b.1 from Subtype.ext ht]

theorem extend_sphere (e : Round 4 ≃ₜ Round 4) :
    ∃ h : D5 ≃ₜ D5, ∀ u : Round 4, h (rim u) = rim (e u) := by
  obtain ⟨s,hs⟩ := cone_onto.hasRightInverse
  let q := (Homeomorph.refl I).prodCongr e
  let f := cone ∘ q ∘ s
  have he (x) : f (cone x) = cone (q x) := compatible_cone e _ _ (hs _)
  have hc : Continuous f := by
    apply (cone.continuous.isClosedMap.isQuotientMap cone.continuous cone_onto).continuous_iff.mpr
    rw [show (f ∘ ⇑cone) = (⇑cone ∘ q) from funext he]
    exact cone.continuous.comp q.continuous
  have hi : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨a,rfl⟩ := cone_onto x
      obtain ⟨b,rfl⟩ := cone_onto y
      rw [he,he] at h
      have ht : cone (q.symm (q a)) = cone (q.symm (q b)) := compatible_cone e.symm _ _ h
      rwa [q.symm_apply_apply,q.symm_apply_apply] at ht
    intro x
    obtain ⟨a,rfl⟩ := cone_onto x
    exact ⟨cone (q.symm a),(he _).trans (congrArg cone (q.apply_symm_apply a))⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hi) hc,fun u => ?_⟩
  change f (rim u) = rim (e u)
  rw [← cone_edge,he]
  exact cone_edge _

end Slicing

end Parafree.Pro.Homology.Transport

end

