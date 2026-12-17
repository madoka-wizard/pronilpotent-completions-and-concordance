module

public import Parafree.IntegralInversion
import Lean.Elab.Tactic.Omega

/-!
# Iteration of the zero coefficient down the normal tower
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

variable (s : Bool)

noncomputable def trace : ℕ → M.D → M.D
  | 0, x => x
  | n+1, x => (P.axis n s).take (trace n x)

theorem trace_mem (m : ℕ) (hx : x ∈ hull M.act ⊤) :
    P.trace s m x ∈ hull M.act (T.N m) := by
  induction m with
  | zero => rw [trace,T.start];exact hx
  | succ m ih => rw [trace];exact Axis.take_into _ ih

@[simp] theorem trace_zero (m : ℕ) : P.trace s m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [trace,ih,Axis.take_zero]

theorem trace_add (m : ℕ) (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤) :
    P.trace s m (x+y) = P.trace s m x + P.trace s m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [trace,trace,trace,ih,Axis.take_add _ (P.trace_mem s m hx) (P.trace_mem s m hy)]

theorem trace_mul_left (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act (T.N m)) :
    P.trace s m (y*x) = y*P.trace s m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [trace,trace,ih (hull_mono (T.antitone (Nat.le_succ m)) hy),
      Axis.take_smul _ (P.trace_mem s m hx) hy]

theorem trace_mul_right (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act (T.N m)) :
    P.trace s m (x*y) = P.trace s m x*y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [trace,trace,ih (hull_mono (T.antitone (Nat.le_succ m)) hy),
      Axis.take_right _ (P.trace_mem s m hx) hy]

theorem trace_conj {g : G} (hg : g ∈ T.H m) (hx : x ∈ hull M.act ⊤) :
    P.trace s m (conj M.act g x) = conj M.act g (P.trace s m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hh := T.desc (Nat.le_succ m) hg
    rw [trace,ih hh,Axis.take_conj _ (P.preserves s hh) (P.trace_mem s m hx),trace]

open scoped Classical in
theorem trace_act (g : G) (m : ℕ) :
    P.trace s m (M.act g) = if g ∈ T.N m then M.act g else 0 := by
  classical
  induction m with
  | zero => rw [trace,if_pos (by rw [T.start];exact Subgroup.mem_top g)]
  | succ m ih =>
    rw [trace,ih]
    by_cases h : g ∈ T.N m
    · rw [if_pos h,Axis.take_act _ h]
    rw [if_neg h,Axis.take_zero,if_neg (fun u => h (T.antitone (Nat.le_succ m) u))]

theorem trace_integral (i n : ℕ) (hx : x ∈ P.ring 0 (i+n)) :
    P.trace s i x ∈ P.ring i n := by
  induction i generalizing n with
  | zero => rw [trace];rwa [Nat.zero_add] at hx
  | succ i ih =>
    rw [trace]
    have hu := ih (n+1) (by rwa [show i+(n+1) = i.succ+n by omega])
    exact (P.mem_next.mp hu).take s

end System

end Parafree.Fractions
