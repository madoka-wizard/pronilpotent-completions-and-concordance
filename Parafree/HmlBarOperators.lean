module

public import Parafree.HmlDeltaTheoremCii
public import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Operators on inhomogeneous group chains
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

abbrev Chains (M : Rep.{0} ℤ G) (n : ℕ) := (Fin n → G) →₀ M

abbrev bd (n : ℕ) : Chains M (n+1) →+ Chains M n :=
  (inhomogeneousChains.d M n).hom.toAddMonoidHom

def pre (a : G) : Chains M n →+ Chains M (n+1) :=
  Finsupp.mapDomain.addMonoidHom (fun v => Fin.cons a v)

theorem pre_single (a : G) (v : Fin n → G) (m : M) :
    pre M a (single v m) = single (Fin.cons a v) m :=
  Finsupp.mapDomain_single

theorem cons_ind {P : Chains M (n+1) → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (h : ∀ a (x : Chains M n), P (pre M a x))
    (x : Chains M (n+1)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single v m =>
    have hh := h (v 0) (single (Fin.tail v) m)
    rwa [pre_single,Fin.cons_self_tail] at hh

def act (a : G) : Chains M n →+ Chains M n :=
  Finsupp.mapRange.addMonoidHom (M.ρ a⁻¹).toAddMonoidHom

theorem act_single (a : G) (v : Fin n → G) (m : M) :
    act M a (single v m) = single v (M.ρ a⁻¹ m) := Finsupp.mapRange_single (hf := map_zero (M.ρ a⁻¹).toAddMonoidHom)

theorem act_pre (a b : G) (x : Chains M n) :
    act M a (pre M b x) = pre M b (act M a x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m => rw [pre_single,act_single,act_single,pre_single]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

def first : Chains M (n+1) →+ Chains M n :=
  Finsupp.liftAddHom fun v => (Finsupp.singleAddHom (Fin.tail v)).comp
    (M.ρ (v 0)⁻¹).toAddMonoidHom

theorem first_single (v : Fin (n+1) → G) (m : M) :
    first M (single v m) = single (Fin.tail v) (M.ρ (v 0)⁻¹ m) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem first_pre (a : G) (x : Chains M n) : first M (pre M a x) = act M a x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m => rw [pre_single,first_single,Fin.tail_cons,Fin.cons_zero,act_single]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

def rem (n : ℕ) : Chains M (n+1) →+ Chains M n := bd M n - first M

theorem bd_eq (x : Chains M (n+1)) : bd M n x = first M x + rem M n x := by
  rw [rem,AddMonoidHom.sub_apply];abel

end Parafree.Adic.Bar

end

/-!
## The inner and last faces after prepending an entry
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

theorem contract_pre (j : Fin (n+1)) (a : G) (v : Fin (n+1) → G) :
    Fin.contractNth j.succ (· * ·) (Fin.cons a v) =
      Fin.cons a (Fin.contractNth j (· * ·) v) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    rfl
  · rw [Fin.cons_succ]
    rcases lt_trichotomy i.val j.val with h|h|h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ h]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ h]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ h,Fin.cons_succ]

theorem contract_first (a b : G) (v : Fin n → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons a (Fin.cons b v)) = Fin.cons (a*b) v := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    rfl
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp

def fuse (a : G) : Chains M n →+ Chains M n :=
  Finsupp.mapDomain.addMonoidHom fun v => Fin.contractNth 0 (· * ·) (Fin.cons a v)

theorem fuse_single (a : G) (v : Fin n → G) (m : M) :
    fuse M a (single v m) = single (Fin.contractNth 0 (· * ·) (Fin.cons a v)) m :=
  Finsupp.mapDomain_single

theorem fuse_pre (a b : G) (x : Chains M n) :
    fuse M a (pre M b x) = pre M (a*b) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m => rw [pre_single,fuse_single,contract_first,pre_single]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem fuse_zero (a : G) (x : Chains M 0) : fuse M a x = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | single v m => rw [fuse_single];exact congrArg (fun u => single u m) (Subsingleton.elim _ _)
  | add x y hx hy => rw [map_add,hx,hy]

end Parafree.Adic.Bar

end

/-!
## Recursion for the sum of all faces except the first
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

theorem rem_single (v : Fin (n+1) → G) (m : M) :
    rem M n (single v m) = ∑ j : Fin (n+1), (-1 : ℤ)^(j.val+1) •
      single (Fin.contractNth j (· * ·) v) m := by
  rw [rem,AddMonoidHom.sub_apply,first_single]
  change inhomogeneousChains.d M n (single v m) - _ = _
  rw [inhomogeneousChains.d_single]
  refine (add_sub_cancel_left _ _).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  let _ : Module ℤ M := M.hV2
  ext v'
  simp only [Finsupp.smul_apply]
  have he := Int.cast_smul_eq_zsmul ℤ ((-1 : ℤ)^(i.val+1))
    ((single (Fin.contractNth i (· * ·) v) m) v')
  rw [Int.cast_id] at he
  exact he

theorem rem_zero (a : G) (x : Chains M 0) : rem M 0 (pre M a x) = -x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m =>
    rw [pre_single,rem_single,Fin.sum_univ_one]
    rw [show Fin.contractNth (0 : Fin 1) (· * ·) (Fin.cons a v) = v from Subsingleton.elim _ _]
    simp
  | add x y hx hy => rw [map_add,map_add,hx,hy];abel

theorem rem_pre (a : G) (x : Chains M (n+1)) :
    rem M (n+1) (pre M a x) = -fuse M a x - pre M a (rem M n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m =>
    rw [pre_single,rem_single,fuse_single,rem_single,Fin.sum_univ_succ]
    simp only [Fin.val_zero,zero_add,pow_one,neg_one_smul]
    rw [sub_eq_add_neg,map_sum,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ,pow_succ _ (i.val+1),mul_neg_one,neg_smul,map_zsmul,pre_single,
      contract_pre]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add,map_add,hx,hy]
    abel

end Parafree.Adic.Bar

end
