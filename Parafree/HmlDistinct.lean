module

public import Parafree.HmlExtension
import Lean.Elab.Tactic.Omega

/-!
# One binary family separated by coefficient sequences in every characteristic
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

open Family
open scoped commutatorElement

variable (k : Type) [Field k]

theorem iter_height (n : ℕ) :
    (raw k 1).ht (iterBracket (letters false) (letters true) n) = 0 := by
  cases n with
  | zero => exact ((raw k 1).ht_unit (letters false)).symm.trans (ht_false k)
  | succ n => exact Chart.ht_comm _ _ _

theorem iter_tr (n : ℕ) : (raw k 1).tr
    (iterBracket (letters false) (letters true) n) n = 1 := by
  induction n with
  | zero =>
    have h := ((raw k 1).tr_unit (letters false)).symm.trans (tr_false k 1)
    exact congrFun h 0
  | succ n ih =>
    have h := ((raw k 1).ht_unit (letters true)).symm.trans (ht_true k)
    rw [iterBracket,Chart.tr_comm_right _ _ _ (iter_height k n),h,zpow_one,shift_apply,
      add_sub_cancel_left,delay_succ]
    exact ih

theorem twist_value {n : ℕ} (h : 2 ∣ n) (bit : Bool) :
    (raw k 1).tr (twist n bit false) n = if bit then 1 else 0 := by
  cases bit with
  | false => rw [twist_off _ _ (by simp),Chart.tr_one]; rfl
  | true => rw [twist_on h,iter_tr]; rfl

theorem twist_prefix (t : ℕ) (bit : Bool) :
    Before ((raw k 1).tr (twist (2+t) bit false)) (2+t) := by
  have hc := (twist_spec (2+t) bit).1 false
  rw [show 2+t = (1+t)+1 by omega] at hc ⊢
  exact ((raw k 1).lower (1+t) hc).2

def code (s : Bits) : Seq k := (plus k).tr (pair s false)

theorem read_bit (s : Bits) (t : ℕ) (h : 2 ∣ 2+t) :
    code k s (2+t) = (raw k 1).tr
      ((along s t).val false * (correct (along s t)).choose false) (2+t) +
        (if s (t/2) then 1 else 0) := by
  have he := (raw k 1).series_eq (pair_proj s false (t+1) (2+t+1) (by omega)) (2+t) le_rfl
  refine he.trans ?_
  change (raw k 1).tr
    (((along s t).val false * (correct (along s t)).choose false) * twist (2+t) (s (t/2)) false)
      (2+t) = _
  rw [Chart.product,Pi.add_apply,initial (twist_prefix k t _) _ _ le_rfl,twist_value k h]

theorem code_injective : Function.Injective (code k) := by
  intro s r h
  have bit (t : ℕ) (he : along s t = along r t) (hd : 2 ∣ 2+t) : s (t/2) = r (t/2) := by
    have hh := congrFun h (2+t)
    rw [read_bit k s t hd,read_bit k r t hd,he,add_right_inj] at hh
    cases hs : s (t/2) <;> cases hr : r (t/2) <;> simp_all only [Bool.false_eq_true,
      if_false,if_true,zero_ne_one,one_ne_zero]
  have equal (t : ℕ) : along s t = along r t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [along,along,ih]
      by_cases hd : 2 ∣ 2+t
      · rw [bit t ih hd]
      apply Subtype.ext
      change (fun i => (along r t).val i * (correct (along r t)).choose i *
        twist (2+t) (s (t/2)) i) =
        (fun i => (along r t).val i * (correct (along r t)).choose i *
        twist (2+t) (r (t/2)) i)
      rw [twist_off _ _ (fun h => hd h.1),twist_off _ _ (fun h => hd h.1)]
  funext i
  have hi := bit (2*i) (equal (2*i)) (by omega)
  rwa [show 2*i/2 = i by omega] at hi

end Parafree.Pro.Homology.Lamp
