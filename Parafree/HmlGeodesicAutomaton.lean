module

public import Parafree.HmlHowson
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Synchronous fellow travelling in thin quadrilaterals
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem Side.aligned (h : C.Side a b S) (hx : x ∈ S) (hy : y ∈ S) :
    C.dist a x + C.dist x y = C.dist a y ∨
    C.dist a y + C.dist x y = C.dist a x := by
  obtain ⟨U,V,hu,hv,rfl⟩ := h.pieces hx
  rcases hy with hy|hy
  · right
    rw [C.symm x y]; exact hu.via hy
  left
  have := hv.via hy
  have := h.via hx
  have := h.via (show y ∈ U ∪ V from Or.inr hy)
  omega

theorem ThinTriangles.quadrilateral (h : C.ThinTriangles k) (hs : C.Side a b S)
    (ht : C.Side c d T) (hac : C.dist a c ≤ 1) (hbd : C.dist b d ≤ 1) :
    C.Gap (2*k+1) S T := by
  obtain ⟨U,hu⟩ := C.shortest a c
  obtain ⟨V,hv⟩ := C.shortest b c
  obtain ⟨W,hw⟩ := C.shortest b d
  intro p hp
  obtain ⟨x,hx,hx'⟩ := h _ _ _ _ _ _ hs hu hv p hp
  rcases hx with hx|hx
  · have := hu.via hx
    have := C.tri p x c
    exact ⟨c,ht.src,by omega⟩
  obtain ⟨y,hy,hy'⟩ := h _ _ _ _ _ _ hv hw ht x hx
  have := C.tri p x y
  rcases hy with hy|hy
  · have := hw.via hy
    have := C.tri p y d
    exact ⟨d,ht.dst,by omega⟩
  exact ⟨y,hy,by omega⟩

theorem ThinTriangles.sync (h : C.ThinTriangles k) (hs : C.Side a b S)
    (ht : C.Side c d T) (hac : C.dist a c ≤ 1) (hbd : C.dist b d ≤ 1)
    (hp : p ∈ S) (hq : q ∈ T)
    (hp' : C.dist a p = min n (C.dist a b)) (hq' : C.dist c q = min n (C.dist c d)) :
    C.dist p q ≤ 4*k+5 := by
  obtain ⟨z,hz,hz'⟩ := h.quadrilateral hs ht hac hbd p hp
  have hh := ht.aligned hz hq
  have h₁ := C.tri a c d
  have h₂ := C.tri c a b
  have h₃ := C.tri a d b
  have h₄ := C.tri c b d
  have h₅ := C.tri a c z
  have h₆ := C.tri c a p
  have h₇ := C.tri a z p
  have h₈ := C.tri c p z
  have h₉ := C.tri p z q
  rw [C.symm c a] at h₂ h₆
  rw [C.symm d b] at h₃
  rw [C.symm z p] at h₇
  omega

end Parafree.Dehn.Cayley

end

/-!
## Geodesic words, padded prefixes and translation
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

def gen (C : Cayley G α) (e : α × Bool) : G := C.eval (letter e)

def read (C : Cayley G α) (w : List (α × Bool)) : G := (w.map C.gen).prod

@[simp] theorem read_nil (C : Cayley G α) : C.read [] = 1 := rfl

@[simp] theorem read_cons (C : Cayley G α) (e : α × Bool) (w : List (α × Bool)) :
    C.read (e::w) = C.gen e * C.read w := rfl

@[simp] theorem read_append (C : Cayley G α) (u v : List (α × Bool)) :
    C.read (u++v) = C.read u * C.read v := by simp [read]

@[simp] theorem read_snoc (C : Cayley G α) (w : List (α × Bool)) (e : α × Bool) :
    C.read (w++[e]) = C.read w * C.gen e := by simp

def Geodesic (C : Cayley G α) (w : List (α × Bool)) : Prop :=
  C.dist 1 (C.read w) = w.length

theorem words (C : Cayley G α) (x : G) : ∃ w, C.Geodesic w ∧ C.read w = x := by
  obtain ⟨g,hg,h⟩ := C.word 1 x
  rw [one_mul] at h
  have rep {g : FreeGroup α} {n : ℕ} (hg : Spells g n) :
      ∃ w, C.read w = C.eval g ∧ w.length = n := by
    induction hg with
    | nil => exact ⟨[],(map_one _).symm,rfl⟩
    | cons e _ ih =>
      obtain ⟨w,hw,hn⟩ := ih
      exact ⟨e::w,by rw [read_cons,hw,map_mul];rfl,by rw [List.length_cons,hn]⟩
  obtain ⟨w,hw,hn⟩ := rep hg
  exact ⟨w,by unfold Geodesic;rw [hw,h,hn],hw.trans h⟩

theorem word_path (C : Cayley G α) (a : G) (w : List (α × Bool)) :
    C.Path a (a*C.read w) (Set.range fun i => a*C.read (w.take i)) w.length := by
  induction w generalizing a with
  | nil =>
    simp only [read_nil,List.take_nil,mul_one,Set.range_const]
    exact .nil _
  | cons e w ih =>
    have he : Set.range (fun i => a*C.read ((e::w).take i)) =
        insert a (Set.range fun i => a*C.gen e*C.read (w.take i)) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        cases i with
        | zero => simp
        | succ i => exact Or.inr ⟨i,mul_assoc _ _ _⟩
      rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,mul_one _⟩
      exact ⟨i+1,(mul_assoc _ _ _).symm⟩
    rw [he,read_cons,← mul_assoc,List.length_cons]
    exact .cons ⟨e,rfl⟩ (ih _)

theorem read_le (C : Cayley G α) (w : List (α × Bool)) :
    C.dist 1 (C.read w) ≤ w.length := by simpa using (C.word_path 1 w).le

theorem Geodesic.take (h : C.Geodesic w) (i : ℕ) :
    C.dist 1 (C.read (w.take i)) = min i w.length := by
  have h₁ := C.read_le (w.take i)
  have h₂ := C.read_le (w.drop i)
  have h₃ := C.tri 1 (C.read (w.take i)) (C.read w)
  have ht : C.dist (C.read (w.take i)) (C.read w) = C.dist 1 (C.read (w.drop i)) := by
    simpa only [mul_one,← read_append,List.take_append_drop] using
      C.dist_left (C.read (w.take i)) 1 (C.read (w.drop i))
  rw [List.length_take] at h₁
  rw [List.length_drop] at h₂
  rw [ht,show C.dist 1 (C.read w) = _ from h] at h₃
  omega

theorem read_step (C : Cayley G α) (w : List (α × Bool)) (i : ℕ) :
    C.dist (C.read (w.take i)) (C.read (w.take (i+1))) ≤ 1 := by
  by_cases hi : i < w.length
  · rw [List.take_succ_eq_append_getElem hi,read_snoc]
    exact C.hop ⟨_,rfl⟩
  rw [List.take_of_length_le (by omega : w.length ≤ i),
    List.take_of_length_le (by omega : w.length ≤ i+1),dist_self]
  omega

end Parafree.Dehn.Cayley

end

/-!
## The synchronous prefix bound for left and right multiplication
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

theorem Geodesic.side (h : C.Geodesic w) (a : G) :
    C.Side a (a*C.read w) (Set.range fun i => a*C.read (w.take i)) := by
  have he : C.dist a (a*C.read w) = w.length :=
    (by simpa only [mul_one] using (C.dist_left a 1 (C.read w)).trans h)
  unfold Side
  rw [he]
  exact C.word_path a w

theorem ThinTriangles.prefixes (h : C.ThinTriangles k) (hu : C.Geodesic u)
    (hv : C.Geodesic v) (ha : C.dist 1 a ≤ 1) (hb : C.dist (C.read u) (a*C.read v) ≤ 1)
    (n : ℕ) :
    C.dist (C.read (u.take n)) (a*C.read (v.take n)) ≤ 4*k+5 := by
  have hv' (x : G) : C.dist a (a*x) = C.dist 1 x :=
    by simpa only [mul_one] using C.dist_left a 1 x
  have hs := hu.side 1
  simp only [one_mul] at hs
  exact h.sync (n := n) hs (hv.side a) ha hb ⟨n,rfl⟩ ⟨n,rfl⟩
    (by rw [hu.take,show C.dist 1 (C.read u) = _ from hu])
    (by rw [hv',hv',hv.take,show C.dist 1 (C.read v) = _ from hv])

/-- An explicit finite-state recognizer, with a left-to-right transition. -/
structure Machine (A : Type v) (Q : Type u) where
  start : Q
  step : Q → A → Q
  accept : Set Q

namespace Machine

variable {A : Type v} {Q : Type u} (M : Machine A Q)

def run (w : List A) : Q := w.foldl M.step M.start

def accepts (w : List A) := M.run w ∈ M.accept

@[simp] theorem run_nil : M.run [] = M.start := rfl
@[simp] theorem run_snoc (w : List A) (a : A) :
    M.run (w++[a]) = M.step (M.run w) a := by simp [run]

end Machine

/-- A vertex difference, bounded in the given word metric. -/
abbrev Window (C : Cayley G α) (R : ℕ) := {x : G // C.dist 1 x ≤ R}

instance [Finite α] (C : Cayley G α) (R : ℕ) : Finite (C.Window R) :=
  (C.finite_ball _ _).to_subtype

def origin (C : Cayley G α) (R : ℕ) : C.Window R := ⟨1,by simp⟩

/-- The state stores the offsets obtainable by a challenger that
moves at most one edge at a time. The flag records a stationary step. -/
def challenger (C : Cayley G α) (R : ℕ) :
    Machine (α × Bool) (Set (C.Window R × Bool)) where
  start := {(C.origin R,false)}
  step S a := {y | ∃ x ∈ S, C.dist x.1.val (C.gen a*y.1.val) ≤ 1 ∧
    (y.2 = true ↔ x.2 = true ∨ x.1.val = C.gen a*y.1.val)}
  accept := {S | (C.origin R,true) ∉ S}

end Parafree.Dehn.Cayley

end

/-!
## Certifying a shorter word with a bounded difference
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

variable {R : ℕ}

theorem challenger_le {z : C.Window R × Bool} (h : z ∈ (C.challenger R).run w) :
    C.dist 1 (C.read w*z.1.val) ≤ w.length ∧
    (z.2 = true → C.dist 1 (C.read w*z.1.val) < w.length) := by
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    have hz : z = (C.origin R,false) := h
    rw [hz]
    simp [origin]
  | append_singleton w a ih =>
    rw [Machine.run_snoc] at h
    obtain ⟨x,hx,he,hb⟩ := h
    obtain ⟨hh,h'⟩ := ih hx
    have hu := C.tri 1 (C.read w*x.1.val) (C.read w*(C.gen a*z.1.val))
    rw [C.dist_left] at hu
    rw [read_snoc,mul_assoc,List.length_append,List.length_singleton]
    refine ⟨by omega,?_⟩
    intro ht
    rcases hb.mp ht with hv|hv
    · have := h' hv;omega
    rw [← hv]
    omega

theorem geodesic_accept (h : C.Geodesic w) (R : ℕ) : (C.challenger R).accepts w := by
  intro hn
  have he := (challenger_le (z := (C.origin R,true)) hn).2 rfl
  change C.dist 1 (C.read w*1) < w.length at he
  rw [mul_one,show C.dist 1 (C.read w) = _ from h] at he
  exact Nat.lt_irrefl _ he

theorem reach_step {x y : C.Window R} {b : Bool} (h : (x,b) ∈ (C.challenger R).run w)
    (hd : C.dist (C.read w*x.val) (C.read (w++[e])*y.val) ≤ 1) :
    ∃ c : Bool, (y,c) ∈ (C.challenger R).run (w++[e]) ∧
      (C.read w*x.val = C.read (w++[e])*y.val → c = true) := by
  rw [Machine.run_snoc,read_snoc,mul_assoc]
  rw [read_snoc,mul_assoc,C.dist_left] at hd
  refine ⟨decide (b = true ∨ x.val = C.gen e*y.val),⟨(x,b),h,hd,by simp⟩,?_⟩
  exact fun hv => decide_eq_true (Or.inr (mul_left_cancel hv))

theorem challenger_trace (p : ℕ → G) (hp : p 0 = 1)
    (hm : ∀ i, C.dist (p i) (p (i+1)) ≤ 1)
    (ht : ∀ i ≤ w.length, C.dist (C.read (w.take i)) (p i) ≤ R) :
    ∃ x : C.Window R, ∃ b : Bool, (x,b) ∈ (C.challenger R).run w ∧
      C.read w*x.val = p w.length := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨C.origin R,false,rfl,(one_mul _).trans hp.symm⟩
  | append_singleton w a ih =>
    obtain ⟨x,b,hx,hx'⟩ := ih (fun i hi => by
      have hh := ht i (by simp;omega)
      rwa [List.take_append_of_le_length hi] at hh)
    let v := w++[a]
    have hv := ht v.length le_rfl
    change C.dist (C.read (v.take v.length)) (p v.length) ≤ R at hv
    rw [List.take_length] at hv
    let y : C.Window R :=
      ⟨(C.read v)⁻¹*p v.length,(C.dist_diff _ _).trans_le hv⟩
    have hy : C.read v*y.val = p v.length := mul_inv_cancel_left _ _
    have hd : C.dist (C.read w*x.val) (C.read (w++[a])*y.val) ≤ 1 := by
      rw [hx',hy]
      simpa only [v,List.length_append,List.length_singleton] using hm w.length
    obtain ⟨c,hc,_⟩ := reach_step hx hd
    exact ⟨y,c,hc,hy⟩

end Parafree.Dehn.Cayley

end

/-!
## Exactly the geodesic words form the language of the finite automaton
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

theorem ThinTriangles.first_failure (h : C.ThinTriangles k) (hw : C.Geodesic w)
    (hf : ¬ C.Geodesic (w++[e])) :
    (C.origin (4*k+5),true) ∈ (C.challenger (4*k+5)).run (w++[e]) := by
  obtain ⟨v,hv,hv'⟩ := C.words (C.read (w++[e]))
  have hlen : v.length ≤ w.length := by
    have := C.read_le (w++[e])
    unfold Geodesic at hf hv
    rw [hv'] at hv
    simp only [List.length_append,List.length_singleton] at this hf
    omega
  have he : C.dist (C.read w) (1*C.read v) ≤ 1 := by
    rw [one_mul,hv',read_snoc]
    exact C.hop ⟨e,rfl⟩
  let p (i : ℕ) := C.read (v.take i)
  have he' (i : ℕ) : C.dist (C.read (w.take i)) (p i) ≤ 4*k+5 := by
    simpa only [one_mul] using h.prefixes hw hv (by simp) he i
  obtain ⟨x,b,hx,hx'⟩ := challenger_trace p rfl (C.read_step v) (fun i _ => he' i)
  have hy : C.read w*x.val = C.read (w++[e])*(C.origin (4*k+5)).val := by
    rw [hx']
    unfold p
    rw [List.take_of_length_le hlen,hv']
    exact (mul_one _).symm
  obtain ⟨c,hc,hc'⟩ := reach_step (y := C.origin (4*k+5)) (e := e) hx (by
    rw [hy,dist_self];omega)
  rwa [hc' hy] at hc

theorem rejected_extension {R : ℕ}
    (h : (C.origin R,true) ∈ (C.challenger R).run w) (a : α × Bool) :
    (C.origin R,true) ∈ (C.challenger R).run (w++[a]) := by
  rw [Machine.run_snoc]
  refine ⟨_,h,?_,by simp⟩
  change C.dist 1 (C.gen a*1) ≤ 1
  rw [mul_one]
  exact C.hop ⟨a,one_mul _⟩

theorem ThinTriangles.geodesic_language (h : C.ThinTriangles k) (w : List (α × Bool)) :
    (C.challenger (4*k+5)).accepts w ↔ C.Geodesic w := by
  refine ⟨?_,fun hw => geodesic_accept hw _⟩
  induction w using List.reverseRecOn with
  | nil => exact fun _ => C.dist_self _
  | append_singleton w a ih =>
    intro hw
    by_contra hf
    by_cases hn : (C.challenger (4*k+5)).accepts w
    · exact hw (h.first_failure (ih hn) hf)
    exact hw (rejected_extension (not_not.mp hn) a)

end Parafree.Dehn.Cayley

end
