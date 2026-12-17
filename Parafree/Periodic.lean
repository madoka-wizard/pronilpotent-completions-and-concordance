module

public import Parafree.Torus
public import Parafree.DualDetection

/-!
# Periodic characters of the kernel

A character of the q-th cyclic cover is given by a character of K fixed
under conjugation by t^q, together with the value at t^q. This computes
the sizes of the kernels of the transposed operators in characteristic p.
-/

@[expose] public section

namespace Parafree.Splitting

universe u

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  (s : Splitting χ) {p q : ℕ}

noncomputable abbrev shift (p : ℕ) := conjMod χ.ker p s.t

noncomputable abbrev periodic (p q : ℕ) :=
  LinearMap.ker ((s.shift p ^ q - 1).dualMap)

theorem mem_periodic (φ : Module.Dual (ZMod p) (ModAb χ.ker p)) :
    φ ∈ s.periodic p q ↔
      ∀ y : χ.ker, φ (modAb p (MulAut.conjNormal (s.t ^ q) y)) = φ (modAb p y) := by
  have he (y : χ.ker) :
      ((s.shift p ^ q - 1).dualMap φ) (modAb p y) =
        φ (modAb p (MulAut.conjNormal (s.t ^ q) y)) - φ (modAb p y) := by
    change φ ((s.shift p ^ q) (modAb p y) - modAb p y) = _
    rw [shift, ← map_pow, conjMod_apply, map_sub]
  constructor
  · intro h y
    rw [← sub_eq_zero, ← he, LinearMap.mem_ker.mp h]
    rfl
  · intro h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := modAb_surjective p x
    rw [he, h, sub_self]
    rfl

noncomputable def restriction (p q : ℕ) (f : cyclicCover χ q →* Cp p) :
    s.periodic p q := by
  let l := modAbLift p (f.comp (intoCover χ q))
  refine ⟨l, (s.mem_periodic l).mpr ?_⟩
  intro y
  have hm : intoCover χ q (MulAut.conjNormal (s.t ^ q) y) =
      s.liftPower q * intoCover χ q y * (s.liftPower q)⁻¹ := by
    apply Subtype.ext
    exact MulAut.conjNormal_apply _ _
  dsimp only [l]
  rw [modAbLift_apply, modAbLift_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    hm, map_mul f, map_mul f, map_inv f, mul_right_comm, mul_inv_cancel, one_mul]

noncomputable def extend (hq : q ≠ 0) (φ : s.periodic p q) (a : Cp p) :
    cyclicCover χ q →* Cp p :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd
    (φ.val (modAb p (s.part x)) + coverHeight x • a.toAdd)) (by
      intro x y
      apply Multiplicative.toAdd.injective
      have hinv := invariant_zpow (s.t ^ q)
        (fun z : χ.ker => φ.val (modAb p z)) ((s.mem_periodic _).mp φ.property)
        (coverHeight x) (s.part y)
      simp only [toAdd_mul, toAdd_ofAdd, Subgroup.coe_mul,
        coverPart_mul, modAb_mul, map_add, coverHeight_mul hq, add_smul]
      rw [hinv, add_add_add_comm])

theorem extend_kernel (hq : q ≠ 0) (φ : s.periodic p q) (a : Cp p) (y : χ.ker) :
    (s.extend hq φ a (intoCover χ q y)).toAdd = φ.val (modAb p y) := by
  change φ.val (modAb p (s.part y)) + coverHeight (intoCover χ q y) • a.toAdd = _
  rw [s.part_kernel, coverHeight_kernel, zero_smul, add_zero]

theorem extend_power (hq : q ≠ 0) (φ : s.periodic p q) (a : Cp p) :
    s.extend hq φ a (s.liftPower q) = a := by
  apply Multiplicative.toAdd.injective
  change φ.val (modAb p (s.part (s.t ^ q))) + coverHeight (s.liftPower q) • a.toAdd = _
  rw [s.part_power, modAb_one, map_zero, s.coverHeight_liftPower hq, one_smul, zero_add]

noncomputable def characterEquiv (p : ℕ) (hq : q ≠ 0) :
    (cyclicCover χ q →* Cp p) ≃ (s.periodic p q × Cp p) where
  toFun f := (s.restriction p q f, f (s.liftPower q))
  invFun x := s.extend hq x.1 x.2
  left_inv f := by
    let a := f (s.liftPower q)
    let φ := s.restriction p q f
    change s.extend hq φ a = f
    apply MonoidHom.ext
    intro x
    have ht : (χ (s.liftPower q)).toAdd = (q : ℤ) := s.height_power _
    obtain ⟨y, n, rfl⟩ := cyclicCover_decompose χ ht x
    have he : s.extend hq φ a (intoCover χ q y) = f (intoCover χ q y) := by
      apply Multiplicative.toAdd.injective
      rw [s.extend_kernel]
      exact modAbLift_apply (p := p) (f.comp (intoCover χ q)) y
    rw [map_mul, map_mul, map_zpow, map_zpow, he, s.extend_power]
  right_inv x := by
    refine Prod.ext ?_ (s.extend_power hq x.1 x.2)
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := modAb_surjective p z
    change modAbLift p ((s.extend hq x.1 x.2).comp (intoCover χ q)) (modAb p y) = _
    rw [modAbLift_apply]
    exact s.extend_kernel hq _ _ _

theorem periodic_card {r : ℕ} (h : CountsPLifts.{u,u} G p r)
    (hp : p.Prime) (hr : 0 < r) (n : ℕ) :
    Nat.card (s.periodic p (p ^ n)) = (p ^ (r - 1)) ^ (p ^ n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hq : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have he := Nat.card_congr (s.characterEquiv p hq)
  have hc : Nat.card (Cp p) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  have hi := cyclicCover_index χ s.surjective (p ^ n)
  have hH := CountsPLifts.normal.{u,0} h hp hr _ hi
  rw [Nat.card_prod, hH.card_hom _ (IsPGroup.of_card
    (n := 1) (hc.trans (pow_one p).symm)), hc, hi, add_comm 1, pow_succ] at he
  rw [← pow_mul, mul_comm (r - 1)]
  exact Nat.eq_of_mul_eq_mul_right hp.pos he.symm

end Parafree.Splitting
