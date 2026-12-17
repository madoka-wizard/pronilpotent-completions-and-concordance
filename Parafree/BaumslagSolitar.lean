module

public import Parafree.FreeKernel
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Exclusion of the actual Baumslag–Solitar presentations

For d > 1 a permutation action on the rationals certifies that the base
generator of the presentation is nontrivial. For d = 1 the two generators
give a split embedding of the direct product of two infinite cyclic groups.
-/

@[expose] public section

namespace Parafree

universe u

namespace BS

def rel (d : ℕ) :=
  FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
    (FreeGroup.of false ^ d)⁻¹

abbrev GroupD (d : ℕ) := PresentedGroup ({rel d} : Set (FreeGroup Bool))

def x (d : ℕ) : GroupD d := PresentedGroup.of false

def t (d : ℕ) : GroupD d := PresentedGroup.of true

theorem relation (d : ℕ) : t d * x d * (t d)⁻¹ = x d ^ d := by
  have he := PresentedGroup.one_of_mem (Set.mem_singleton (rel d))
  rw [rel, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, map_pow] at he
  exact he

variable {G : Type u} [Group G]

def realize {d : ℕ} (a b : G) (h : b * a * b⁻¹ = a ^ d) : GroupD d →* G :=
  PresentedGroup.toGroup (f := fun z : Bool => if z then b else a) (by
    rintro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    rw [rel, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, map_pow,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact h)

@[simp] theorem realize_x {d : ℕ} (a b : G) (h : b * a * b⁻¹ = a ^ d) :
    realize a b h (x d) = a := by
  rw [realize, x, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem realize_t {d : ℕ} (a b : G) (h : b * a * b⁻¹ = a ^ d) :
    realize a b h (t d) = b := by
  rw [realize, t, PresentedGroup.toGroup.of]
  rfl

theorem x_ne_one {d : ℕ} (hd : 0 < d) : x d ≠ 1 := by
  let a := Equiv.addRight (1 : ℚ)
  let b := Equiv.mulLeft₀ (d : ℚ) (Nat.cast_ne_zero.mpr hd.ne')
  have hp (n : ℕ) (y : ℚ) : (a ^ n) y = y + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
      rfl
  have hr : b * a * b⁻¹ = a ^ d := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Equiv.ext
    intro y
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp]
    exact (mul_add (d : ℚ) y 1).trans (by rw [mul_one]; rfl)
  intro h
  have he : a = 1 := (realize_x a b hr).symm.trans ((congrArg (realize a b hr) h).trans
    (map_one _))
  have hz : (0 : ℚ) + 1 = 0 := DFunLike.congr_fun he 0
  exact one_ne_zero ((zero_add _).symm.trans hz)

abbrev Pair := Multiplicative ℤ × Multiplicative ℤ

def pair : Pair →* GroupD 1 := MonoidHom.mk'
    (fun z => x 1 ^ z.1.toAdd * t 1 ^ z.2.toAdd) (by
      intro a b
      have hc : Commute (t 1) (x 1) := by
        have he := relation 1
        rw [pow_one, mul_inv_eq_iff_eq_mul] at he
        exact he
      simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
      exact ((hc.zpow_zpow a.2.toAdd b.1.toAdd).mul_mul_mul_comm _ _).symm)

theorem pair_injective : Function.Injective pair := by
  let a : Pair := (Multiplicative.ofAdd 1,1)
  let b : Pair := (1,Multiplicative.ofAdd 1)
  have he : b * a * b⁻¹ = a ^ (1 : ℕ) := by rw [pow_one, mul_comm b, mul_inv_cancel_right]
  apply Function.LeftInverse.injective (g := realize a b he)
  intro z
  change realize a b he (x 1 ^ z.1.toAdd * t 1 ^ z.2.toAdd) = z
  rw [map_mul, map_zpow, map_zpow, realize_x, realize_t]
  apply Prod.ext <;> apply Multiplicative.toAdd.injective <;> simp [a,b]

end BS

def NoBS (G : Type u) [Group G] : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ f : BS.GroupD d →* G, ¬ Function.Injective f

variable {G : Type u} [Group G]

theorem noBS_of_centralizers_residual (hc : CyclicCentralizers G)
    (hr : ∀ p : ℕ, p.Prime → ResiduallyP G p) : NoBS G := by
  intro d hd f hf
  rcases hd.eq_or_lt with h | h
  · subst d
    exact no_int_pair_embedding_of_cyclic_centralizers hc (f.comp BS.pair)
      (hf.comp BS.pair_injective)
  · have he := congrArg f (BS.relation d)
    rw [map_mul, map_mul, map_inv, map_pow] at he
    exact BS.x_ne_one hd (hf ((eq_one_of_conjugate_pow_of_residually_all_primes hr h he).trans
      f.map_one.symm))

theorem NoBS.of_injective {H : Type*} [Group H] (h : NoBS G)
    (f : H →* G) (hf : Function.Injective f) : NoBS H :=
  fun d hd g hg => h d hd (f.comp g) (hf.comp hg)

end Parafree
