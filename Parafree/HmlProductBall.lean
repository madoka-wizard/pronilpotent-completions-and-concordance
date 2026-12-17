module

public import Parafree.HmlCompactTheoremF

/-!
# A radial identification of the Euclidean five-ball with the product of two disks
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot


abbrev E := ℂ × Three
abbrev Box := UnitDisk E

def directions : Round 4 ≃ₜ Skin E := by
  have h : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]
    simp [Module.finrank_prod]
  exact radialHomeo (ContinuousLinearEquiv.ofFinrankEq (by
    simp only [E,Three,finrank_euclideanSpace,Fintype.card_fin,Module.finrank_prod,h]))

def coneBox : C(I × Round 4,Box) where
  toFun z := ⟨z.1.val • (directions z.2).val,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg z.1.property.1,skin_norm,mul_one]
    exact z.1.property.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (directions.continuous.comp continuous_snd))

theorem normBox (z : I × Round 4) : ‖(coneBox z).val‖ = z.1.val := by
  change ‖z.1.val • (directions z.2).val‖ = _
  rw [norm_smul,Real.norm_of_nonneg z.1.property.1,skin_norm,mul_one]

theorem box_onto : Function.Surjective coneBox := by
  intro z
  by_cases hz : z.val = 0
  · have := round_path 3
    obtain ⟨u⟩ := (inferInstance : Nonempty (Round 4))
    exact ⟨(0,u),Subtype.ext ((zero_smul ℝ _).trans hz.symm)⟩
  have h := norm_ne_zero_iff.mpr hz
  let u : Skin E := ⟨‖z.val‖⁻¹ • z.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h])⟩
  refine ⟨(⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩,
    directions.symm u),Subtype.ext ?_⟩
  change ‖z.val‖ • (directions (directions.symm u)).val = z.val
  rw [Homeomorph.apply_symm_apply]
  exact smul_inv_smul₀ h _

theorem same_fibres (a b : I × Round 4) : cone a = cone b ↔ coneBox a = coneBox b := by
  have ht : a.1.val = b.1.val → (cone a = cone b ↔ coneBox a = coneBox b) := by
    intro hr
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change a.1.val • a.2.val = b.1.val • b.2.val ↔
      a.1.val • (directions a.2).val = b.1.val • (directions b.2).val
    rw [hr]
    by_cases hz : b.1.val = 0
    · simp [hz]
    rw [(smul_right_injective _ hz).eq_iff,(smul_right_injective _ hz).eq_iff,
      ← Subtype.ext_iff,← Subtype.ext_iff,directions.injective.eq_iff]
  exact ⟨fun h => (ht ((cone_norm a).symm.trans (h ▸ cone_norm b))).mp h,
    fun h => (ht ((normBox a).symm.trans (h ▸ normBox b))).mpr h⟩

theorem box_chart : ∃ e : D5 ≃ₜ Box, ∀ x, ‖(e x).val‖ = ‖x.val‖ := by
  obtain ⟨s,hs⟩ := cone_onto.hasRightInverse
  let f := coneBox ∘ s
  have hv (x) : f (cone x) = coneBox x := (same_fibres _ _).mp (hs _)
  have hc : Continuous f := by
    apply (cone.continuous.isClosedMap.isQuotientMap cone.continuous cone_onto).continuous_iff.mpr
    rw [show (f ∘ ⇑cone) = coneBox from funext hv]
    exact coneBox.continuous
  have hi : Function.Bijective f := by
    constructor
    · intro x y h
      exact (hs x).symm.trans (((same_fibres _ _).mpr h).trans (hs y))
    intro x
    obtain ⟨a,rfl⟩ := box_onto x
    exact ⟨cone a,hv a⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hi) hc,fun x => ?_⟩
  exact (normBox (s x)).trans ((cone_norm _).symm.trans (congrArg (fun z : D5 => ‖z.val‖) (hs x)))

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

