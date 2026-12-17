module

public import Parafree.Magnus
import Lean.Elab.Tactic.Omega

/-!
# The degree filtration and the commutator formula
-/

@[expose] public section

namespace Parafree.Magnus

universe u

open scoped commutatorElement

variable {α : Type u} [DecidableEq α] {x y : FreeGroup α} {i j : ℕ}

def Deep (x : FreeGroup α) (n : ℕ) : Prop :=
  ∀ w : List α, w.length < n → coeff x w = 0

theorem deep_one (x : FreeGroup α) : Deep x 1 := by
  intro w h
  have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hw,coeff_nil]

theorem Deep.mono (hx : Deep x i) (h : j ≤ i) : Deep x j :=
  fun w hw => hx w (hw.trans_le h)

theorem Deep.conv (hx : Deep x i) (hy : Deep y j) (w : List α) (h : w.length < i+j) :
    Magnus.conv (coeff x) (coeff y) w = 0 := by
  apply conv_vanish
  rintro a b rfl
  rw [List.length_append] at h
  by_cases ha : a.length < i
  · rw [hx a ha, zero_mul]
  · rw [hy b (by omega), mul_zero]

theorem coeff_mul_of_deep (x y : FreeGroup α) (hx : Deep x i) (hy : Deep y j)
    (w : List α) (h : w.length < i+j) :
    coeff (x*y) w = coeff x w + coeff y w := by
  rw [coeff_mul, Pi.add_apply, Pi.add_apply, hx.conv hy w h, add_zero]

theorem Deep.mul (hx : Deep x i) (hy : Deep y i) : Deep (x*y) i := by
  intro w hw
  rw [coeff_mul_of_deep x y hx hy w (by omega), hx w hw, hy w hw, zero_add]

theorem deep_of_mul (x y : FreeGroup α) (n : ℕ)
    (h : ∀ w : List α, w.length < n → coeff (x*y) w = coeff y w) : Deep x n := by
  induction n with
  | zero => exact fun _ hw => False.elim (Nat.not_lt_zero _ hw)
  | succ n ih =>
    have hn := ih (fun w hw => h w (by omega))
    intro w hw
    have e := h w hw
    rw [coeff_mul_of_deep _ _ hn (deep_one y) w hw] at e
    omega

theorem Deep.inv (hx : Deep x i) : Deep x⁻¹ i := by
  apply deep_of_mul _ x
  intro w hw
  simp [hx w hw]

def filtration (α : Type u) [DecidableEq α] (i : ℕ) : Subgroup (FreeGroup α) where
  carrier := {x | Deep x i}
  one_mem' := fun w _ => by simp
  mul_mem' := fun hx hy => Deep.mul hx hy
  inv_mem' := fun hx => Deep.inv hx

theorem Deep.commutator (hx : Deep x i) (hy : Deep y j) : Deep ⁅x,y⁆ (i+j) := by
  apply deep_of_mul _ (y*x)
  intro w hw
  have h : ⁅x,y⁆ * (y*x) = x*y := by simp [commutatorElement_def,mul_assoc]
  rw [h, coeff_mul_of_deep _ _ hx hy w hw, coeff_mul_of_deep _ _ hy hx w (by omega), add_comm]

theorem coeff_commutator (hx : Deep x i) (hy : Deep y j) (w : List α)
    (hw : w.length ≤ i+j) :
    coeff ⁅x,y⁆ w = conv (coeff x) (coeff y) w - conv (coeff y) (coeff x) w := by
  have h : ⁅x,y⁆ * (y*x) = x*y := by simp [commutatorElement_def,mul_assoc]
  have e := congrArg (fun z => coeff z w) h
  change coeff (⁅x,y⁆ * (y*x)) w = coeff (x*y) w at e
  rw [coeff_mul_of_deep _ _ (hx.commutator hy) (deep_one _) w (by omega),
    coeff_mul y x, coeff_mul x y] at e
  simp only [Pi.add_apply] at e
  omega

theorem lowerCentral_le_filtration (α : Type u) [DecidableEq α] (n : ℕ) :
    lowerCentral (FreeGroup α) n ≤ filtration α (n+1) := by
  induction n with
  | zero => exact fun x _ => deep_one x
  | succ n ih =>
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    exact Deep.commutator (show Deep x (n+1) from ih hx) (deep_one y)

theorem deep_of_mem (hx : x ∈ lowerCentral (FreeGroup α) i) : Deep x (i+1) :=
  lowerCentral_le_filtration α i hx

theorem Deep.coeff_zpow (hx : Deep x i) (k : ℤ) (w : List α) (hw : w.length ≤ i) :
    coeff (x ^ k) w = k * coeff x w := by
  have hs (l : ℤ) : coeff (x ^ (l+1)) w = coeff (x ^ l) w + coeff x w := by
    rw [zpow_add, zpow_one]
    exact coeff_mul_of_deep _ _ (deep_one _) hx w (by omega)
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [hs,ih,add_mul,one_mul]
  | pred n ih =>
    have e := hs (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at e
    rw [sub_mul,one_mul]
    omega

end Parafree.Magnus
