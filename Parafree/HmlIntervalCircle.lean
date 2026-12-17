module

public import Parafree.HmlZeroGroup

/-!
# The interval quotient and its positively oriented generator via monodromy
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Relations


def turn : Path (0:MeridianCircle) 0 :=
  ⟨⟨fun t => (t.val : MeridianCircle),(AddCircle.continuous_mk' _).comp continuous_subtype_val⟩,
    AddCircle.coe_zero _,AddCircle.coe_period _⟩

def period : FundamentalGroup MeridianCircle 0 ≃* Multiplicative ℤ := by
  let h := AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)
  let t := h.fundamentalGroupEquiv (x := (0:MeridianCircle)) ⟨0,AddCircle.coe_zero _⟩
  exact (t.trans (unopComm _)).trans (AddEquiv.toMultiplicative integralTranslations.symm)

theorem one_turn : period (cls turn) = Multiplicative.ofAdd 1 := by
  let h := AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)
  let c := AddCircle.isCoveringMap_coe (1:ℝ)
  let a : ↥((fun x : ℝ => (x:MeridianCircle)) ⁻¹' {(0:MeridianCircle)}) :=
    ⟨0,AddCircle.coe_zero _⟩
  let b : ↥((fun x : ℝ => (x:MeridianCircle)) ⁻¹' {(0:MeridianCircle)}) :=
    ⟨1,AddCircle.coe_period _⟩
  let w : Path a.val b.val := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl⟩
  have hm : c.monodromy (cls turn) a = b := by
    apply c.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk w)
    rfl
  let z := Multiplicative.ofAdd (integralTranslations 1)
  have he : h.fundamentalGroupToMulOpposite a (cls turn) = MulOpposite.op z := by
    apply h.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    change (1:ℤ) • (1:ℝ) + 0 = (c.monodromy (cls turn) a).val
    rw [hm,one_zsmul,add_zero]
  apply (AddEquiv.toMultiplicative integralTranslations).injective
  change AddEquiv.toMultiplicative integralTranslations
    ((AddEquiv.toMultiplicative integralTranslations).symm
      (MulOpposite.unop (h.fundamentalGroupToMulOpposite a (cls turn)))) = z
  rw [he,MulEquiv.apply_symm_apply]
  rfl

variable {A : Type} [TopologicalSpace A] {o : A}

def traverse (p : Path o o) : C(MeridianCircle,A) :=
  ⟨AddCircle.liftIco 1 0 p.extend,AddCircle.liftIco_zero_continuous
    (p.extend_zero.trans p.extend_one.symm) p.continuous_extend.continuousOn⟩

theorem traverse_zero (p : Path o o) : traverse p 0 = o := by
  change AddCircle.liftIco (1:ℝ) 0 p.extend 0 = _
  rw [← AddCircle.coe_zero (1:ℝ),AddCircle.liftIco_zero_coe_apply
    (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩),p.extend_zero]

theorem traverse_turn (p : Path o o) (t : I) : traverse p (turn t) = p t := by
  rcases t.property.2.eq_or_lt with he|hl
  · have ht : t = 1 := Subtype.ext he
    rw [ht,turn.target,traverse_zero,p.target]
  change AddCircle.liftIco (1:ℝ) 0 p.extend (t.val:MeridianCircle) = _
  rw [AddCircle.liftIco_zero_coe_apply (show t.val ∈ Ico 0 1 from ⟨t.property.1,hl⟩),
    p.extend_apply t.property]

end Relations

end Slicing

end Parafree.Pro.Homology.Transport

end

