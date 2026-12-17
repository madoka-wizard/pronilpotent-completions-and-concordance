module

public import Parafree.Syzygy
public import Parafree.IntegralShift

/-!
# The cyclic step attached to a character on a subgroup

Choose the inverse of the lift of +1 for right translation. Its action
on the coinvariants of the relative ideal will be conjugation by the
original lift, exactly the convention of the integral shift lemma.
-/

@[expose] public section

noncomputable section

namespace Parafree

universe u

variable {G : Type u} [Group G]

namespace Relative.Step

variable {K H : Subgroup G} (s : Relative.Step K H)

def abShift : AddMonoid.End (Ab K) :=
  MonoidHom.toAdditive (Abelianization.map s.conjugate)

theorem abShift_ab (x : K) : s.abShift (ab x) = ab (s.conjugate x) :=
  congrArg Additive.ofMul (Abelianization.map_of _ _)

def NoFixed : Prop := ∀ x : Ab K, s.abShift x = x → x = 0

end Relative.Step

namespace Splitting

variable {H : Subgroup G} (χ : H →* Multiplicative ℤ)

abbrev ambientKernel := χ.ker.map H.subtype

def ambientEquiv : χ.ker ≃* ambientKernel χ :=
  χ.ker.equivMapOfInjective H.subtype H.subtype_injective

theorem mem_ambient (x : H) :
    x.val ∈ ambientKernel χ ↔ χ x = 1 := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
    exact (Subtype.ext he : y = x) ▸ (MonoidHom.mem_ker.mp hy)
  · intro hx
    exact Subgroup.mem_map.mpr ⟨x, MonoidHom.mem_ker.mpr hx, rfl⟩

theorem ambient_le : ambientKernel χ ≤ H := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
  exact y.property

variable {χ} (s : Splitting χ)

def step : Relative.Step (ambientKernel χ) H where
  le := ambient_le χ
  t := s.t.val⁻¹
  ht := H.inv_mem s.t.property
  normalize x := by
    rw [inv_inv]
    constructor
    · intro hx
      have hh := ambient_le χ hx
      have hxH : x ∈ H := by
        simpa [mul_assoc] using H.mul_mem (H.inv_mem s.t.property) (H.mul_mem hh s.t.property)
      let y : H := ⟨x,hxH⟩
      have he := (mem_ambient χ (s.t * y * s.t⁻¹)).mp hx
      apply (mem_ambient χ y).mpr
      simpa [mul_right_comm] using he
    · intro hx
      let y : H := ⟨x, ambient_le χ hx⟩
      apply (mem_ambient χ (s.t * y * s.t⁻¹)).mpr
      rw [map_mul, map_mul, (mem_ambient χ y).mp hx, map_inv, mul_one, mul_inv_cancel]
  independent n m h := by
    have he := (mem_ambient χ (((s.t⁻¹) ^ n)⁻¹ * (s.t⁻¹) ^ m)).mp h
    have hh := congrArg Multiplicative.toAdd he
    simp [s.ht] at hh
    omega
  generates x hx := by
    let y : H := ⟨x,hx⟩
    refine ⟨(s.part y).val.val, (mem_ambient χ _).mpr
      (MonoidHom.mem_ker.mp (s.part y).property), -(χ y).toAdd, ?_⟩
    rw [zpow_neg, inv_zpow, inv_inv]
    exact congrArg Subtype.val (s.reconstruct y).symm

theorem step_conjugate (x : χ.ker) :
    s.step.conjugate (ambientEquiv χ x) = ambientEquiv χ (MulAut.conjNormal s.t x) := by
  apply Subtype.ext
  change (s.t.val⁻¹)⁻¹ * x.val.val * s.t.val⁻¹ =
    (MulAut.conjNormal s.t x).val.val
  rw [inv_inv, MulAut.conjNormal_apply]
  rfl

theorem step_noFixed
    (hs : Function.Injective (s.integralShift - 1 : AddMonoid.End (Ab χ.ker))) :
    s.step.NoFixed := by
  let e := (ambientEquiv χ).abelianizationCongr.toAdditive
  have he (x : χ.ker) : e (ab x) = ab (ambientEquiv χ x) :=
    congrArg Additive.ofMul (Abelianization.map_of (ambientEquiv χ).toMonoidHom x)
  intro z hz
  obtain ⟨x,rfl⟩ := e.surjective z
  have hc : s.step.abShift (e x) = e (s.integralShift x) := by
    obtain ⟨y,rfl⟩ := ab_surjective x
    rw [he, Relative.Step.abShift_ab, s.step_conjugate, s.integralShift_ab, he]
  have hx : s.integralShift x = x := e.injective (hc.symm.trans hz)
  have h0 : x = 0 := by
    apply hs
    rw [map_zero]
    exact sub_eq_zero.mpr hx
  rw [h0, map_zero]

end Splitting

end Parafree
