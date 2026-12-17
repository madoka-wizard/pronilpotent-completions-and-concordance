module

public import Parafree.HmlFamily
public import Mathlib.GroupTheory.SemidirectProduct
import Lean.Elab.Tactic.Omega

/-!
# The two actions of the shift on coefficient sequences
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

variable (k : Type) [Field k]

abbrev Seq (k : Type) := ℕ → k

/-- Multiplication by the parameter of a power series. -/
def delay : Module.End k (Seq k) where
  toFun x := fun n => match n with
    | 0 => 0
    | j+1 => x j
  map_add' x y := by ext n; cases n <;> simp
  map_smul' c x := by ext n; cases n <;> simp

variable {k}

@[simp] theorem delay_zero (x : Seq k) : delay k x 0 = 0 := rfl
@[simp] theorem delay_succ (x : Seq k) (i : ℕ) : delay k x (i+1) = x i := rfl

theorem delay_inj : Function.Injective (delay k) := by
  intro x y he
  exact funext fun i => congrFun he (i+1)

variable (k)

theorem shift_bijective : Function.Bijective (1 + delay k : Module.End k (Seq k)) := by
  constructor
  · intro x y h
    change x + delay k x = y + delay k y at h
    ext i
    induction i with
    | zero => simpa using congrFun h 0
    | succ i ih => simpa [ih] using congrFun h (i+1)
  · intro y
    let x : Seq k := Nat.rec (y 0) (fun n a => y (n+1) - a)
    refine ⟨x,?_⟩
    change x + delay k x = y
    ext i
    cases i with
    | zero => simp [x]
    | succ i => exact sub_add_cancel _ _

def shift : Seq k ≃ₗ[k] Seq k := LinearEquiv.ofBijective _ (shift_bijective k)

def marker : Seq k
  | 0 => 1
  | _+1 => 0

def action : Multiplicative ℤ →* MulAut (Multiplicative (Seq k)) where
  toFun z := AddEquiv.toMultiplicative ((shift k) ^ z.toAdd).toAddEquiv
  map_one' := by
    ext x
    change ((shift k) ^ (0 : ℤ)) _ _ = _
    rw [zpow_zero]
    rfl
  map_mul' z w := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    change ((shift k) ^ (z.toAdd + w.toAdd)) x.toAdd =
      ((shift k) ^ z.toAdd) (((shift k) ^ w.toAdd) x.toAdd)
    rw [zpow_add,LinearEquiv.mul_apply]

variable {k}

theorem shift_apply (x : Seq k) : shift k x = x + delay k x := rfl

theorem shift_inv (x : Seq k) : (shift k)⁻¹ x + delay k ((shift k)⁻¹ x) = x :=
  (shift k).apply_symm_apply x

def Before (x : Seq k) (n : ℕ) := ∀ j < n, x j = 0

theorem initial {x : Seq k} {n : ℕ} (h : Before x n) (z : ℤ) :
    ∀ i ≤ n, ((shift k)^z) x i = x i := by
  induction z using Int.induction_on with
  | zero => rw [zpow_zero]; exact fun _ _ => rfl
  | succ z ih =>
    rw [add_comm,zpow_add,zpow_one,LinearEquiv.mul_apply,shift_apply]
    intro i hi
    rw [Pi.add_apply,ih i hi]
    cases i with
    | zero => rw [delay_zero,add_zero]
    | succ i => rw [delay_succ,ih i (by omega),h i hi,add_zero]
  | pred z ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,LinearEquiv.mul_apply]
    intro i hi
    have hu := shift_inv (((shift k)^(-(z:ℤ))) x)
    induction i with
    | zero => simpa only [Pi.add_apply,delay_zero,add_zero] using
        (congrFun hu 0).trans (ih _ hi)
    | succ i hi' =>
      have he := (congrFun hu (i+1)).trans (ih _ hi)
      rw [Pi.add_apply,delay_succ,hi' (by omega),h i hi,add_zero] at he
      exact he

theorem turn_equal {x y : Seq k} {n : ℕ} (h : ∀ i ≤ n, x i = y i) (z : ℤ) :
    ((shift k)^z) x n = ((shift k)^z) y n := by
  have hb : Before (x-y) n := fun i hi => sub_eq_zero.mpr (h i hi.le)
  have he := initial hb z n le_rfl
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,h n le_rfl,sub_self] at he
  exact sub_eq_zero.mp he

end Parafree.Pro.Homology.Lamp
