module

public import Parafree.HmlBarOperators
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The signed insertion operator and its alternating identities
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

def next (f : Chains M n →+ Chains M (n+1)) : Chains M (n+1) →+ Chains M (n+2) :=
  Finsupp.liftAddHom fun v => (pre M (v 0)).comp (f.comp (Finsupp.singleAddHom (Fin.tail v)))

theorem next_pre (f : Chains M n →+ Chains M (n+1)) (a : G) (x : Chains M n) :
    next M f (pre M a x) = pre M a (f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m =>
    rw [pre_single,next,Finsupp.liftAddHom_apply_single,Fin.cons_zero,Fin.tail_cons]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

/-- Insert the new group entry in all positions with alternating signs. -/
def ins (t : G) : (n : ℕ) → Chains M n →+ Chains M (n+1)
  | 0 => pre M t
  | n+1 => pre M t - next M (ins t n)

theorem ins_zero (t : G) (x : Chains M 0) : ins M t 0 x = pre M t x := rfl

theorem ins_pre (t a : G) (x : Chains M n) :
    ins M t (n+1) (pre M a x) = pre M t (pre M a x) - pre M a (ins M t n x) := by
  rw [ins,AddMonoidHom.sub_apply,next_pre]

theorem ins_square (t : G) (x : Chains M n) : ins M t (n+1) (ins M t n x) = 0 := by
  induction n with
  | zero => rw [ins_zero,ins_pre,ins_zero,sub_self]
  | succ n ih =>
    refine cons_ind M (P := fun x => ins M t (n+2) (ins M t (n+1) x) = 0)
      (by simp) (fun _ _ h h' => by rw [map_add,map_add,h,h',add_zero]) ?_ x
    intro a y
    rw [ins_pre,map_sub,ins_pre,ins_pre,ins_pre,ih,map_zero,map_sub]
    abel

theorem ins_swap (s t : G) (x : Chains M n) :
    ins M s (n+1) (ins M t n x) = -ins M t (n+1) (ins M s n x) := by
  induction n with
  | zero => rw [ins_zero,ins_zero,ins_pre,ins_pre,ins_zero,ins_zero,neg_sub]
  | succ n ih =>
    refine cons_ind M (P := fun x => ins M s (n+2) (ins M t (n+1) x) =
      -ins M t (n+2) (ins M s (n+1) x))
      (by simp) (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,h,h'];abel) ?_ x
    intro a y
    rw [ins_pre,ins_pre,map_sub,map_sub,ins_pre,ins_pre,ins_pre,ins_pre,ins_pre,ins_pre,
      ih,map_neg,map_sub,map_sub]
    abel

end Parafree.Adic.Bar

end

/-!
## The action of a central element is homotopic to the identity
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

theorem act_ins (a t : G) (x : Chains M n) :
    act M a (ins M t n x) = ins M t n (act M a x) := by
  induction n with
  | zero => rw [ins_zero,ins_zero,act_pre]
  | succ n ih =>
    refine cons_ind M (P := fun x => act M a (ins M t (n+1) x) =
      ins M t (n+1) (act M a x))
      (by simp) (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,h,h']) ?_ x
    intro b y
    rw [ins_pre,map_sub,act_pre,act_pre,act_pre,ins_pre,ih]

theorem fuse_ins (a t : G) (x : Chains M n) :
    fuse M a (ins M t n x) =
      pre M (a*t) x - pre M t (fuse M a x) + ins M t n (fuse M a x) := by
  cases n with
  | zero => rw [ins_zero,ins_zero,fuse_pre,fuse_zero];abel
  | succ n =>
    refine cons_ind M (P := fun x => fuse M a (ins M t (n+1) x) =
      pre M (a*t) x - pre M t (fuse M a x) + ins M t (n+1) (fuse M a x))
      (by simp) (fun _ _ h h' => by
        rw [map_add,map_add,map_add,map_add,map_add,map_add,h,h'];abel) ?_ x
    intro b y
    rw [ins_pre,map_sub,fuse_pre,fuse_pre,fuse_pre,ins_pre]
    abel

theorem rem_ins (t : G) (ht : ∀ a : G, t*a = a*t) (x : Chains M (n+1)) :
    rem M (n+1) (ins M t (n+1) x) + ins M t n (rem M n x) = -x := by
  induction n with
  | zero =>
    refine cons_ind M (P := fun x =>
      rem M 1 (ins M t 1 x) + ins M t 0 (rem M 0 x) = -x) (by simp)
      (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,add_add_add_comm,h,h'];abel) ?_ x
    intro a y
    rw [ins_pre,ins_zero,map_sub,rem_pre,rem_pre,fuse_pre,fuse_pre,ht,rem_zero,rem_zero,
      ins_zero,map_neg,map_neg]
    abel
  | succ n ih =>
    refine cons_ind M (P := fun x =>
      rem M (n+2) (ins M t (n+2) x) + ins M t (n+1) (rem M (n+1) x) = -x) (by simp)
      (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,add_add_add_comm,h,h'];abel) ?_ x
    intro a y
    have hh := eq_sub_of_add_eq (ih y)
    rw [ins_pre,map_sub,rem_pre,rem_pre,fuse_pre,ht,rem_pre,fuse_ins,hh]
    simp only [map_sub,map_neg,ins_pre]
    abel

theorem homotopy (t : G) (ht : ∀ a : G, t*a = a*t) (x : Chains M (n+1)) :
    bd M (n+1) (ins M t (n+1) x) + ins M t n (bd M n x) = act M t x - x := by
  have hh : first M (ins M t (n+1) x) = act M t x - ins M t n (first M x) := by
    refine cons_ind M (P := fun x => first M (ins M t (n+1) x) =
      act M t x - ins M t n (first M x))
      (by simp) (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,map_add,h,h'];abel) ?_ x
    intro a y
    rw [ins_pre,map_sub,first_pre,first_pre,first_pre,act_ins]
  rw [bd_eq,bd_eq,hh,map_add,eq_sub_of_add_eq (rem_ins M t ht x)]
  abel

theorem homotopy_zero (t : G) (x : Chains M 0) : bd M 0 (ins M t 0 x) = act M t x - x := by
  rw [ins_zero,bd_eq,first_pre,rem_zero,sub_eq_add_neg]

end Parafree.Adic.Bar

end
