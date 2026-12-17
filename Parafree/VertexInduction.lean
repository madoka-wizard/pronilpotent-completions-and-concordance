module

public import Parafree.OptimalSpan
import Lean.Elab.Tactic.Omega

/-!
# Sides of one region complementary to the corridors
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

inductive Side : Type u
  | stick (x : P.B) (hx : P.len x ≤ 1)
  | up (a : P.A) {w : P.Input} {n k : ℕ} (h : P.Span w a.val n k)
  | down (a : P.A) {w : P.Input} {n k : ℕ} (h : P.Span w (P.β a) n k)

variable {P}

namespace Side

def input : P.Side → P.Input
  | stick x _ => P.base x
  | @up _ _ _ _ w _ _ _ => P.stable*w*P.stable⁻¹
  | @down _ _ _ _ w _ _ _ => P.stable⁻¹*w*P.stable

def val : P.Side → P.B
  | stick x _ => x
  | up a _ => P.β a
  | down a _ => a.val

def size : P.Side → ℕ
  | stick _ _ => 1
  | @up _ _ _ _ _ n _ _ | @down _ _ _ _ _ n _ _ => n+2

def area : P.Side → ℕ
  | stick _ _ => 0
  | @up _ _ _ a _ _ k _ | @down _ _ _ a _ _ k _ => k + P.len a.val

def mark : P.Side → Bool
  | down _ _ => true
  | _ => false

def charge (a : P.Side) : ℕ := if a.mark then P.len a.val else 0

theorem span (a : P.Side) : P.Span a.input a.val a.size a.area := by
  cases a with
  | stick x hx => exact .atom x hx
  | up a h => exact .up a h
  | down a h => exact .down a h

theorem pos (a : P.Side) : 0 < a.size := by
  cases a <;> simp [size]

end Side

def outside (l : List P.Side) : P.Input := (l.map Side.input).prod
def inside (l : List P.Side) : P.B := (l.map Side.val).prod
def budget (l : List P.Side) : ℕ := (l.map Side.size).sum
def area (l : List P.Side) : ℕ := (l.map Side.area).sum
def charge (l : List P.Side) : ℕ := (l.map Side.charge).sum

@[simp] theorem outside_cons (a : P.Side) (l : List P.Side) :
    outside (a::l) = a.input * outside l := by simp [outside]

@[simp] theorem outside_append (l r : List P.Side) :
    outside (l++r) = outside l * outside r := by simp [outside]

@[simp] theorem inside_cons (a : P.Side) (l : List P.Side) :
    inside (a::l) = a.val * inside l := by simp [inside]

@[simp] theorem inside_append (l r : List P.Side) :
    inside (l++r) = inside l * inside r := by simp [inside]

@[simp] theorem budget_cons (a : P.Side) (l : List P.Side) :
    budget (a::l) = a.size + budget l := by simp [budget]

@[simp] theorem budget_append (l r : List P.Side) :
    budget (l++r) = budget l + budget r := by simp [budget]

@[simp] theorem area_cons (a : P.Side) (l : List P.Side) :
    area (a::l) = a.area + area l := by simp [area]

@[simp] theorem area_append (l r : List P.Side) :
    area (l++r) = area l + area r := by simp [area]

@[simp] theorem charge_cons (a : P.Side) (l : List P.Side) :
    charge (a::l) = a.charge + charge l := by simp [charge]

@[simp] theorem charge_append (l r : List P.Side) :
    charge (l++r) = charge l + charge r := by simp [charge]

theorem span_list (l : List P.Side) : P.Span (outside l) (inside l) (budget l) (area l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [outside_cons,inside_cons,budget_cons,area_cons]
    exact a.span.mul ih

end Parafree.Coherence.SplitHNN

end

/-!
## Opening a diagram at a base region
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

def Tight (l : List P.Side) : Prop :=
  inside l = 1 ∧ P.Minimal (outside l) (budget l) (area l)

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

variable {l r : List P.Side}

theorem Side.singleton (a : P.Side) :
    outside [a] = a.input ∧ inside [a] = a.val ∧ budget [a] = a.size ∧ SplitHNN.area [a] = a.area := by
  simp [outside,inside,budget,SplitHNN.area]

theorem Span.sides (h : P.Span w x n k) :
    ∃ l : List P.Side, outside l = w ∧ inside l = x ∧ budget l = n ∧ area l = k := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,rfl,rfl⟩
  | atom a ha => exact ⟨_,(Side.stick a ha).singleton⟩
  | mul _ _ i j =>
    obtain ⟨l,rfl,rfl,rfl,rfl⟩ := i
    obtain ⟨r,rfl,rfl,rfl,rfl⟩ := j
    exact ⟨l++r,outside_append _ _,inside_append _ _,budget_append _ _,area_append _ _⟩
  | up a ha _ => exact ⟨_,(Side.up a ha).singleton⟩
  | down a ha _ => exact ⟨_,(Side.down a ha).singleton⟩

theorem Tight.rotate (h : P.Tight (l++r)) : P.Tight (r++l) := by
  rcases h with ⟨hv,hm⟩
  rw [inside_append] at hv
  rw [outside_append,budget_append,area_append] at hm
  constructor
  · rw [inside_append,eq_inv_of_mul_eq_one_left hv,mul_inv_cancel]
  rw [outside_append,budget_append,area_append,Nat.add_comm (budget r),
    Nat.add_comm (area r)]
  exact hm.rotate

theorem Tight.openAt {a : P.Side} {o : List P.Side} (h : P.Tight ((l++a::r)++o)) :
    P.Tight (a::(r++o++l)) := by
  rw [List.append_assoc,List.cons_append] at h
  exact h.rotate

theorem Tight.test (h : P.Tight l) {v : P.Input} {y : P.B} {j m : ℕ}
    (hs : P.Span v y m j) (hv : v = outside l) (hy : y = inside l) (hb : m = budget l) :
    area l ≤ j := by
  rw [hv,hy,h.1,hb] at hs
  exact h.2 _ _ (IsConj.refl _) hs

end Parafree.Coherence.SplitHNN

end

/-!
## Reconnecting two free-factor sides cannot decrease area
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

variable {l r : List P.Side}

theorem Tight.reconnect {p q r : List P.Side} {a b : P.A} (h₁ : P.Span u (P.β a) n k)
    (h₂ : P.Span v (P.β b) m j)
    (h : P.Tight (p ++ (Side.down a h₁ :: (q ++ Side.down b h₂ :: r))))
    (d : P.A) (hd : inside q = d.val) :
    P.len a.val + P.len b.val ≤ P.len d.val + P.len (a*d*b).val := by
  have hw : P.Span (outside q) d.val (budget q) (area q) := hd ▸ span_list q
  have hj : P.Span (u * (P.stable * outside q * P.stable⁻¹) * v) (P.β (a*d*b))
      (n + (budget q + 2) + m) (k + (area q + P.len d.val) + j) := by
    rw [map_mul,map_mul]
    exact (h₁.mul (Span.up d hw)).mul h₂
  have hs := (span_list p).mul ((Span.down (a*d*b) hj).mul (span_list r))
  have hk := h.test hs (by
      simp only [outside_append,outside_cons,Side.input,mul_assoc])
    (by simp only [inside_append,inside_cons,Side.val,Subgroup.coe_mul,hd,mul_assoc])
    (by simp only [budget_append,budget_cons,Side.size]; omega)
  simp only [area_append,area_cons,Side.area] at hk
  omega

theorem Tight.shortcut {p q r : List P.Side} {a b : P.A} (h₁ : P.Span u (P.β a) n k)
    (h₂ : P.Span v (P.β b) m j)
    (h : P.Tight (p ++ (Side.down a h₁ :: (q ++ Side.down b h₂ :: r))))
    (a₁ a₂ b₁ b₂ c : P.Tape)
    (ha : P.word a.val = a₁ ++ FreeGroup.invRev c ++ a₂)
    (hb : P.word b.val = b₁ ++ c ++ b₂)
    (he : P.read a₂ * inside q * P.read b₁ = 1) : c = [] := by
  have hva : P.read a₂ ∈ P.A :=
    P.read_pure (P.pure_sub (P.pure_word a)
      (List.IsInfix.sublist ⟨a₁ ++ FreeGroup.invRev c,[],by rw [List.append_nil,← ha]⟩))
  have hvb : P.read b₁ ∈ P.A :=
    P.read_pure (P.pure_sub (P.pure_word b)
      (List.IsInfix.sublist ⟨[],c ++ b₂,by simp only [List.nil_append,hb,List.append_assoc]⟩))
  have hd : inside q = (P.read a₂)⁻¹ * (P.read b₁)⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_left he]
    simp only [inv_mul_cancel_left]
  let d : P.A := ⟨inside q,hd.symm ▸ P.A.mul_mem (P.A.inv_mem hva) (P.A.inv_mem hvb)⟩
  have hineq := h.reconnect h₁ h₂ d rfl
  have hdl : P.len d.val ≤ a₂.length + b₁.length := by
    change P.len (inside q) ≤ _
    rw [hd]
    apply (P.len_mul _ _).trans
    rw [P.len_inv,P.len_inv]
    exact Nat.add_le_add (P.len_read_le _) (P.len_read_le _)
  have he' : (a*d*b).val = P.read a₁ * P.read b₂ := by
    have h₃ := (P.read_word a.val).symm
    have h₄ := (P.read_word b.val).symm
    rw [ha,P.read_append,P.read_append,P.read_rev] at h₃
    rw [hb,P.read_append,P.read_append] at h₄
    change a.val * inside q * b.val = _
    rw [h₃,h₄,hd]
    simp only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]
  have hel : P.len (a*d*b).val ≤ a₁.length + b₂.length := by
    rw [he']
    exact (P.len_mul _ _).trans (Nat.add_le_add (P.len_read_le _) (P.len_read_le _))
  have hh : (P.word a.val).length + (P.word b.val).length ≤
      a₂.length + b₁.length + (a₁.length + b₂.length) :=
    hineq.trans (Nat.add_le_add hdl hel)
  rw [ha,hb] at hh
  simp only [List.length_append,FreeGroup.invRev_length] at hh
  exact List.length_eq_zero_iff.mp (by omega)

end Parafree.Coherence.SplitHNN

end

/-!
## Re-rooting through one corridor and accounting for its two sides
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

def BoundAt (D n : ℕ) : Prop :=
  ∀ (w : P.Input) (x : P.B) (k : ℕ), P.Span w x n k → ∀ o : List P.Side,
    x * inside o = 1 → P.Minimal (w * outside o) (n + budget o) (k + area o) →
    k + charge o ≤ D * (n + o.length)

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

variable {l r : List P.Side}

variable {a : P.A} {D : ℕ}

theorem Minimal.slide {b : P.Input} (h : P.Minimal (u*v*w*b) n k) :
    P.Minimal (v*(w*b*u)) n k := by
  rw [mul_assoc,mul_assoc] at h
  simpa only [mul_assoc] using h.rotate

theorem Tight.upCost (hw : P.Span w a.val n k) (ht : P.Tight (Side.up a hw::l))
    (ih : P.BoundAt D n) : k + P.len a.val ≤ D * (n+1) := by
  obtain ⟨hv,hm⟩ := ht
  simp only [inside_cons,Side.val] at hv
  have he : inside l = P.β a⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right hv
  have ho : P.Span (outside l) (P.β a⁻¹) (budget l) (area l) := he ▸ span_list l
  let e := Side.down a⁻¹ ho
  simp only [outside_cons,budget_cons,area_cons,Side.input,Side.size,Side.area] at hm
  obtain ⟨eo,ev,eb,ea⟩ := e.singleton
  have hb : n + budget [e] = n+2+budget l := by
    rw [eb]; change n + (budget l + 2) = _; omega
  have ha : k + area [e] = k + P.len a.val + area l := by
    rw [ea]
    change k + (area l + P.len (a⁻¹).val) = _
    rw [Subgroup.coe_inv,P.len_inv]
    omega
  have hc : charge [e] = P.len a.val := by
    change P.len (a⁻¹).val + 0 = _
    rw [Subgroup.coe_inv,P.len_inv,add_zero]
  rw [← hc]
  apply ih _ _ _ hw [e]
  · rw [ev]; exact mul_inv_cancel _
  rw [hb,ha,eo]
  exact hm.slide

theorem Tight.downCost (hw : P.Span w (P.β a) n k) (ht : P.Tight (Side.down a hw::l))
    (ih : P.BoundAt D n) : k ≤ D * (n+1) := by
  obtain ⟨hv,hm⟩ := ht
  simp only [inside_cons,Side.val] at hv
  have he : inside l = (a⁻¹).val := eq_inv_of_mul_eq_one_right hv
  have ho : P.Span (outside l) (a⁻¹).val (budget l) (area l) := he ▸ span_list l
  let e := Side.up a⁻¹ ho
  simp only [outside_cons,budget_cons,area_cons,Side.input,Side.size,Side.area] at hm
  obtain ⟨eo,ev,eb,ea⟩ := e.singleton
  have hb : n + budget [e] = n+2+budget l := by
    rw [eb]; change n + (budget l + 2) = _; omega
  have ha : k + area [e] = k + P.len a.val + area l := by
    rw [ea]
    change k + (area l + P.len (a⁻¹).val) = _
    rw [Subgroup.coe_inv,P.len_inv]
    omega
  apply ih _ _ _ hw [e]
  · rw [ev]
    change P.β a * P.β a⁻¹ = 1
    rw [map_inv,mul_inv_cancel]
  rw [hb,ha,eo]
  exact hm.slide

theorem Tight.side {e : P.Side} (ht : P.Tight (e::l)) (he : e.size ≤ n)
    (ih : ∀ i < n, P.BoundAt D i) : e.area + D ≤ e.charge + D * e.size := by
  cases e with
  | stick x hx => simp [Side.area,Side.charge,Side.mark,Side.size]
  | @up a w m k h =>
    change m+2 ≤ n at he
    have hh := ht.upCost h (ih m (by omega))
    change k + P.len a.val + D ≤ 0 + D * (m+2)
    rw [Nat.mul_succ] at hh
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  | @down a w m k h =>
    change m+2 ≤ n at he
    have hh := ht.downCost h (ih m (by omega))
    change k + P.len a.val + D ≤ P.len a.val + D * (m+2)
    rw [Nat.mul_succ] at hh
    rw [Nat.mul_succ,Nat.mul_succ]
    omega

end Parafree.Coherence.SplitHNN

end

/-!
## Summing the local region estimates over the entire diagram
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

def LocalBound (D : ℕ) : Prop :=
  ∀ l : List P.Side, P.Tight l → charge l ≤ D*l.length

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

variable {l r : List P.Side}

variable {D : ℕ}

theorem area_sum (l : List P.Side)
    (h : ∀ (p : List P.Side) (e : P.Side) (q : List P.Side), l = p ++ e::q →
      e.area + D ≤ e.charge + D*e.size) :
    area l + D*l.length ≤ charge l + D*budget l := by
  induction l with
  | nil => simp [area,charge,budget]
  | cons a l ih =>
    have h₁ := h [] a l rfl
    have h₂ := ih (fun p e q he => h (a::p) e q (congrArg (List.cons a) he))
    rw [area_cons,List.length_cons,charge_cons,budget_cons,Nat.mul_succ,Nat.mul_add]
    omega

theorem LocalBound.global (h : P.LocalBound D) (n : ℕ) : P.BoundAt D n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w x k hw o hx hm
    obtain ⟨l,hl,hv,hb,ha⟩ := hw.sides
    have ht : P.Tight (l++o) := by
      constructor
      · rw [inside_append,hv,hx]
      rw [outside_append,budget_append,area_append,hl,hb,ha]
      exact hm
    have hs : area l + D*l.length ≤ charge l + D*budget l := by
      apply area_sum
      intro p e q he
      rw [he] at ht hb
      rw [budget_append,budget_cons] at hb
      exact ht.openAt.side (by omega : e.size ≤ n) ih
    have hh := h _ ht
    rw [charge_append,List.length_append,Nat.mul_add] at hh
    rw [ha,hb] at hs
    rw [Nat.mul_add]
    omega

theorem LocalBound.estimate (h : P.LocalBound D) (hs : P.Span w 1 n k)
    (hm : P.Minimal w n k) : k ≤ D*n := by
  apply h.global n _ _ _ hs []
  · exact one_mul _
  simpa only [outside,budget,area,List.map_nil,List.prod_nil,List.sum_nil,mul_one,add_zero]
    using hm

theorem LocalBound.hyperbolic (h : P.LocalBound D) : WordHyperbolic G := by
  refine ⟨P.Letter,inferInstance,⟨⟨P.eval,P.eval_surj,P.rels,P.finite_rels,P.valid_rels,D,?_⟩⟩⟩
  intro w n hw he
  exact fills_of_minimal D (fun _ _ _ => h.estimate) hw he

end Parafree.Coherence.SplitHNN

end
