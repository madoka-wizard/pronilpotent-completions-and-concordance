module

public import Parafree.Basic
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# The integral Magnus coefficients

A letter acts as left multiplication by 1 + X on functions on words.
The inverse is defined recursively. Commutation with right convolution
gives the multiplication rule without any completion machinery.
-/

@[expose] public section

namespace Parafree.Magnus

universe u

variable {α : Type u}

abbrev Series (α : Type u) := List α → ℤ

def unit : Series α
  | [] => 1
  | _ :: _ => 0

def conv (f g : Series α) : Series α
  | [] => f [] * g []
  | a :: w => f [] * g (a :: w) + conv (fun u => f (a :: u)) g w

@[simp] theorem conv_zero (g : Series α) : conv 0 g = 0 := by
  ext w
  induction w with
  | nil => simp [conv]
  | cons a w ih =>
    change 0 * g (a :: w) + conv 0 g w = 0
    rw [ih, zero_mul, zero_add]
    rfl

@[simp] theorem unit_conv (g : Series α) : conv unit g = g := by
  ext w
  cases w with
  | nil => simp [conv,unit]
  | cons a w =>
    change 1 * g (a :: w) + conv 0 g w = g (a :: w)
    simp

@[simp] theorem conv_unit (f : Series α) : conv f unit = f := by
  ext w
  induction w generalizing f with
  | nil => simp [conv,unit]
  | cons a w ih => simp [conv,unit,ih]

theorem conv_add (f g h : Series α) : conv (f+g) h = conv f h + conv g h := by
  ext w
  induction w generalizing f g with
  | nil => simp [conv,add_mul]
  | cons a w ih =>
    simp only [conv, Pi.add_apply, add_mul]
    rw [show (fun u => f (a :: u) + g (a :: u)) =
      (fun u => f (a :: u)) + (fun u => g (a :: u)) from rfl, ih,Pi.add_apply]
    abel

theorem add_conv (f g h : Series α) : conv f (g+h) = conv f g + conv f h := by
  ext w
  induction w generalizing f with
  | nil => simp [conv,mul_add]
  | cons a w ih =>
    simp only [conv, Pi.add_apply, mul_add, ih]
    abel

theorem conv_vanish {f g : Series α} {w : List α}
    (h : ∀ a b, a ++ b = w → f a * g b = 0) : conv f g w = 0 := by
  induction w generalizing f with
  | nil => exact h [] [] rfl
  | cons c w ih =>
    rw [conv, h [] _ rfl, zero_add]
    exact ih fun a b ha => h (c :: a) b (congrArg (List.cons c) ha)

theorem conv_split {f g : Series α} (a b : List α)
    (h : ∀ u v, u ++ v = a ++ b → u ≠ a → f u * g v = 0) :
    conv f g (a ++ b) = f a * g b := by
  induction a generalizing f with
  | nil =>
    cases b with
    | nil => rfl
    | cons c b =>
      rw [List.nil_append, conv, conv_vanish, add_zero]
      exact fun u v hu => h (c :: u) v (congrArg (List.cons c) hu) (by simp)
  | cons c a ih =>
    rw [List.cons_append, conv, h [] (c :: (a ++ b)) rfl (by simp), zero_add]
    exact ih fun u v hu hn => h (c :: u) v (congrArg (List.cons c) hu)
      (fun he => hn (List.cons.inj he).2)

section

variable [DecidableEq α]

def shift (a : α) (f : Series α) : Series α
  | [] => f []
  | b :: w => f (b :: w) + if a = b then f w else 0

def unshift (a : α) (f : Series α) : Series α
  | [] => f []
  | b :: w => f (b :: w) - if a = b then unshift a f w else 0

def letter (a : α) : Equiv.Perm (Series α) where
  toFun := shift a
  invFun := unshift a
  left_inv f := by
    funext w
    induction w with
    | nil => rfl
    | cons b w ih => rw [unshift, ih, shift, add_sub_cancel_right]
  right_inv f := by
    funext w
    cases w with
    | nil => rfl
    | cons b w => rw [shift, unshift, sub_add_cancel]

theorem letter_conv (a : α) (f g : Series α) :
    letter a (conv f g) = conv (letter a f) g := by
  funext w
  change shift a (conv f g) w = conv (shift a f) g w
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases h : a = b
    · have he : (fun u => shift a f (b :: u)) = (fun u => f (b :: u)) + f := by
        funext u
        simp [shift,h]
      rw [shift, if_pos h, conv, conv, he, conv_add, Pi.add_apply, add_assoc]
      rfl
    · have he : (fun u => shift a f (b :: u)) = (fun u => f (b :: u)) := by
        funext u
        simp [shift,h]
      rw [shift, if_neg h, add_zero, conv, conv, he]
      rfl

def action : FreeGroup α →* Equiv.Perm (Series α) := FreeGroup.lift letter

theorem action_conv (x : FreeGroup α) (f g : Series α) :
    action x (conv f g) = conv (action x f) g := by
  induction x generalizing f with
  | C1 => rw [map_one]; rfl
  | of a => rw [action,FreeGroup.lift_apply_of]; exact letter_conv a f g
  | inv_of a ih =>
    apply (action (FreeGroup.of a)).injective
    rw [map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply, ih, Equiv.apply_symm_apply]
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx, Equiv.Perm.mul_apply]

theorem action_nil (x : FreeGroup α) (f : Series α) :
    action x f [] = f [] := by
  induction x generalizing f with
  | C1 => rw [map_one]; rfl
  | of a => rw [action,FreeGroup.lift_apply_of]; rfl
  | inv_of a ih =>
    rw [map_inv, ← ih ((action (FreeGroup.of a))⁻¹ f), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  | mul x y hx hy => rw [map_mul, Equiv.Perm.mul_apply, hx, hy]

/-- The nonconstant part of the expansion, extended by zero at the empty word. -/
def coeff (x : FreeGroup α) : Series α := action x unit - unit

@[simp] theorem coeff_nil (x : FreeGroup α) : coeff x [] = 0 := by
  rw [coeff, Pi.sub_apply, action_nil, sub_self]

@[simp] theorem coeff_one : coeff (1 : FreeGroup α) = 0 := by
  rw [coeff,map_one, Equiv.Perm.one_apply, sub_self]

theorem coeff_of (a : α) (w : List α) :
    coeff (FreeGroup.of a) w = if w = [a] then 1 else 0 := by
  cases w with
  | nil => simp
  | cons b w =>
    rw [coeff,Pi.sub_apply,action,FreeGroup.lift_apply_of]
    change shift a unit (b :: w) - unit (b :: w) = _
    cases w <;> simp [shift,unit,eq_comm]

theorem coeff_mul (x y : FreeGroup α) :
    coeff (x * y) = coeff x + coeff y + conv (coeff x) (coeff y) := by
  have he (z : FreeGroup α) : action z unit = coeff z + unit := by simp [coeff]
  have hm : action (x*y) unit = conv (action x unit) (action y unit) := by
    rw [map_mul, Equiv.Perm.mul_apply, ← action_conv, unit_conv]
  rw [coeff, hm, he x, he y, conv_add, unit_conv, add_conv, conv_unit]
  abel

end

end Parafree.Magnus
