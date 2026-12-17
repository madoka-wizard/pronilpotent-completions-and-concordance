module

public import Parafree.CyclicIndex
public import Parafree.ModAb

/-!
# The kernel and height coordinates of an integral character
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {q p : ℕ}

structure Splitting (χ : G →* Multiplicative ℤ) where
  t : G
  ht : (χ t).toAdd = 1

namespace Splitting

variable (s : Splitting χ)

noncomputable def choose (hχ : Function.Surjective χ) : Splitting χ :=
  ⟨Function.surjInv hχ (Multiplicative.ofAdd 1),
    congrArg Multiplicative.toAdd (Function.surjInv_eq hχ _)⟩

include s in
theorem surjective : Function.Surjective χ := by
  intro z
  refine ⟨s.t ^ z.toAdd, Multiplicative.toAdd.injective ?_⟩
  rw [map_zpow, toAdd_zpow, s.ht, zsmul_eq_mul, Int.cast_id, mul_one]

def part (g : G) : χ.ker :=
  ⟨g * (s.t ^ (χ g).toAdd)⁻¹, by
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    simp [s.ht]⟩

@[simp] theorem part_one : s.part 1 = 1 := by
  apply Subtype.ext
  simp [part]

theorem part_kernel (x : χ.ker) : s.part x = x := by
  apply Subtype.ext
  simp [part, MonoidHom.mem_ker.mp x.property]

theorem part_mul (x y : G) : s.part (x * y) =
    s.part x * MulAut.conjNormal (s.t ^ (χ x).toAdd) (s.part y) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, MulAut.conjNormal_apply]
  simp [part, zpow_add, mul_assoc]

theorem reconstruct (x : G) : (s.part x).val * s.t ^ (χ x).toAdd = x :=
  inv_mul_cancel_right _ _

theorem height_power (q : ℕ) : (χ (s.t ^ q)).toAdd = (q : ℤ) := by
  rw [map_pow, toAdd_pow, s.ht, nsmul_eq_mul, mul_one]

def liftPower (q : ℕ) : cyclicCover χ q :=
  ⟨s.t ^ q, (mem_cyclicCover χ _).mpr (by rw [s.height_power])⟩

@[simp] theorem part_power (q : ℕ) : s.part (s.t ^ q) = 1 := by
  apply Subtype.ext
  change s.t ^ q * (s.t ^ (χ (s.t ^ q)).toAdd)⁻¹ = 1
  rw [s.height_power, zpow_natCast, mul_inv_cancel]

def coverHeight (x : cyclicCover χ q) : ℤ := (χ x).toAdd / q

theorem coverHeight_spec (x : cyclicCover χ q) :
    (q : ℤ) * coverHeight x = (χ x).toAdd :=
  Int.mul_ediv_cancel' ((mem_cyclicCover χ _).mp x.property)

theorem coverHeight_mul (hq : q ≠ 0) (x y : cyclicCover χ q) :
    coverHeight (x * y) = coverHeight x + coverHeight y := by
  apply mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hq)
  rw [mul_add, coverHeight_spec, coverHeight_spec, coverHeight_spec, Subgroup.coe_mul,
    map_mul, toAdd_mul]

@[simp] theorem coverHeight_kernel (x : χ.ker) : coverHeight (intoCover χ q x) = 0 := by
  change (χ x).toAdd / (q : ℤ) = 0
  rw [MonoidHom.mem_ker.mp x.property, toAdd_one, Int.zero_ediv]

theorem coverHeight_liftPower (hq : q ≠ 0) : coverHeight (s.liftPower q) = 1 := by
  apply mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hq)
  rw [coverHeight_spec, mul_one]
  exact s.height_power q

theorem coverPart_mul (x y : cyclicCover χ q) :
    s.part (x.val * y.val) = s.part x *
      MulAut.conjNormal ((s.t ^ q) ^ coverHeight x) (s.part y) := by
  rw [part_mul, ← coverHeight_spec x, zpow_mul, zpow_natCast]

theorem invariant_zpow {H : Subgroup G} [H.Normal] (t : G) {A : Type*} (F : H → A)
    (h : ∀ y : H, F (MulAut.conjNormal t y) = F y) (n : ℤ) (y : H) :
    F (MulAut.conjNormal (t ^ n) y) = F y := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, map_one]; rfl
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, map_mul, MulAut.mul_apply, h, ih]
  | pred n ih =>
    have hp (m : ℤ) : t * t ^ m = t ^ (m + 1) := by rw [add_comm, zpow_add, zpow_one]
    rw [← h (MulAut.conjNormal (t ^ (-(n : ℤ) - 1)) y), ← MulAut.mul_apply, ← map_mul,
      hp, sub_add_cancel, ih]

end Splitting

end Parafree
