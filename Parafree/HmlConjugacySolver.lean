module

public import Parafree.HmlCorollaryBOne
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Bounded prefix conjugates in a thin Cayley graph
-/

namespace Parafree.Dehn.Cayley

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
  {a b u v w : List (α × Bool)} {k : ℕ}

theorem ThinTriangles.left_word (h : C.ThinTriangles k) (hu : C.Geodesic u)
    (hv : C.Geodesic v) (he : C.read u = C.read a * C.read v) (i : ℕ) :
    C.dist (C.read (u.take i)) (C.read a * C.read (v.take i)) ≤
      (a.length + 1) * (4*k+5) := by
  induction a generalizing u with
  | nil =>
    have hd : C.dist (C.read u) (C.read [] * C.read v) ≤ 1 := by rw [he,dist_self]; omega
    simpa only [List.length_nil,Nat.zero_add,one_mul] using
      h.prefixes hu hv (by simp) hd i
  | cons e a ih =>
    obtain ⟨z,hz,hz'⟩ := C.words (C.read a * C.read v)
    rw [read_cons,mul_assoc,← hz'] at he
    have hg : C.dist 1 (C.gen e) ≤ 1 := by simpa using C.read_le [e]
    have h₁ := h.prefixes hu hz hg (by rw [he,dist_self];omega) i
    have h₂ := ih hz hz'
    have h₃ := C.tri (C.read (u.take i)) (C.gen e * C.read (z.take i))
      (C.gen e * (C.read a * C.read (v.take i)))
    rw [C.dist_left] at h₃
    rw [read_cons,mul_assoc,List.length_cons,Nat.succ_mul]
    omega

theorem ThinTriangles.right_word (h : C.ThinTriangles k) (hu : C.Geodesic u)
    (hv : C.Geodesic v) (he : C.read u = C.read v * C.read a) (i : ℕ) :
    C.dist (C.read (u.take i)) (C.read (v.take i)) ≤ (a.length + 1) * (4*k+5) := by
  induction a using List.reverseRecOn generalizing u with
  | nil =>
    have hd : C.dist (C.read u) (1 * C.read v) ≤ 1 := by simp [he]
    simpa only [List.length_nil,Nat.zero_add,one_mul] using
      h.prefixes hu hv (by simp) hd i
  | append_singleton a e ih =>
    obtain ⟨z,hz,hz'⟩ := C.words (C.read v * C.read a)
    rw [read_snoc,← mul_assoc,← hz'] at he
    have hd : C.dist (C.read u) (1 * C.read z) ≤ 1 := by
      rw [one_mul,C.symm,he]
      exact C.hop ⟨e,rfl⟩
    have h₁ := h.prefixes hu hz (by simp) hd i
    rw [one_mul] at h₁
    have h₂ := ih hz hz'
    have h₃ := C.tri (C.read (u.take i)) (C.read (z.take i)) (C.read (v.take i))
    rw [List.length_append,List.length_singleton,Nat.succ_mul]
    omega

def traceAt (C : Cayley G α) (b : List (α × Bool)) (w : List (α × Bool)) (i : ℕ) : G :=
  (C.read (w.take i))⁻¹ * C.read b * C.read (w.take i)

def radius (k m n : ℕ) := (m+1)*(4*k+5) + (n+1)*(4*k+5)

theorem ThinTriangles.trace_bound (h : C.ThinTriangles k) (hw : C.Geodesic w)
    (he : C.read w * C.read a = C.read b * C.read w) (i : ℕ) :
    C.dist 1 (C.traceAt b w i) ≤ radius k a.length b.length := by
  obtain ⟨u,hu,hu'⟩ := C.words (C.read w * C.read a)
  have hl := h.left_word hu hw (hu'.trans he) i
  have hr := h.right_word hu hw hu' i
  have ht := C.tri (C.read (w.take i)) (C.read (u.take i)) (C.read b * C.read (w.take i))
  rw [C.symm (C.read (w.take i)) (C.read (u.take i))] at ht
  rw [← C.dist_left (C.read (w.take i)),traceAt,mul_one,← mul_assoc,mul_inv_cancel_left]
  exact ht.trans (Nat.add_le_add hr hl)

end Parafree.Dehn.Cayley

/-!
## Deleting a repeated prefix value and bounding the conjugator
-/

namespace Parafree.Dehn.Cayley

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
  {a b u v w : List (α × Bool)} {k : ℕ}

def Intertwines (C : Cayley G α) (a b w : List (α × Bool)) :=
  C.read w * C.read a = C.read b * C.read w

def Least (C : Cayley G α) (a b w : List (α × Bool)) :=
  C.Intertwines a b w ∧ ∀ u, C.Intertwines a b u → w.length ≤ u.length

theorem shortest_conjugator (h : IsConj (C.read a) (C.read b)) :
    ∃ w, C.Least a b w ∧ C.Geodesic w := by
  classical
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  obtain ⟨u,_,hu⟩ := C.words g
  have hex : ∃ n : ℕ, ∃ w, C.Intertwines a b w ∧ w.length = n :=
    ⟨u.length,u,by rw [Intertwines,hu]; exact mul_inv_eq_iff_eq_mul.mp hg,rfl⟩
  obtain ⟨w,hw,hl⟩ := Nat.find_spec hex
  have hm (u) (h : C.Intertwines a b u) : w.length ≤ u.length :=
    hl.le.trans (Nat.find_min' hex ⟨u,h,rfl⟩)
  refine ⟨w,⟨hw,hm⟩,le_antisymm (C.read_le w) ?_⟩
  obtain ⟨v,hv,he⟩ := C.words (C.read w)
  rw [← he,show C.dist 1 (C.read v) = _ from hv]
  exact hm v (by unfold Intertwines; rw [he]; exact hw)

theorem Least.erase (h : C.Least a b w) {i j : ℕ}
    (he : C.traceAt b w i = C.traceAt b w j) (hj : j ≤ w.length) : j ≤ i := by
  have inter (k : ℕ) :
      C.read (w.take k) * C.traceAt b w k = C.read b * C.read (w.take k) := by
    unfold traceAt
    group
  have hd : C.read (w.drop j) * C.read a = C.traceAt b w j * C.read (w.drop j) := by
    apply mul_left_cancel (a := C.read (w.take j))
    rw [← mul_assoc,← read_append,List.take_append_drop,h.1,← mul_assoc,inter,
      mul_assoc,← read_append _ (w.take j),List.take_append_drop]
  have hs : C.Intertwines a b (w.take i ++ w.drop j) := by
    rw [Intertwines,read_append,mul_assoc,hd,← he,← mul_assoc,inter,mul_assoc]
  have hm := h.2 _ hs
  rw [List.length_append,List.length_take,List.length_drop] at hm
  omega

theorem Least.separate (h : C.Least a b w) :
    Function.Injective (fun i : Fin (w.length+1) => C.traceAt b w i.val) := by
  intro i j he
  exact Fin.ext (le_antisymm (h.erase (i := j.val) (j := i.val) he.symm (by omega))
    (h.erase he (by omega)))

/-- All words of length at most n, with possible repetition if the alphabet repeats. -/
def enumerate (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap fun x => (enumerate l n).map (x :: ·)

theorem mem_enumerate {l : List α} (hl : ∀ x, x ∈ l) {u : List α} {n : ℕ}
    (hu : u.length ≤ n) : u ∈ enumerate l n := by
  induction n generalizing u with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,enumerate]
  | succ n ih =>
    cases u with
    | nil => simp [enumerate]
    | cons x u =>
      rw [enumerate]
      refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨x,hl x,?_⟩))
      exact List.mem_map.mpr ⟨u,ih (by simpa using hu),rfl⟩

def limit (l : List α) (k m n : ℕ) := (enumerate l (radius k m n)).length

theorem ThinTriangles.bound (h : C.ThinTriangles k) {l : List (α × Bool)}
    (hl : ∀ x, x ∈ l) (hab : IsConj (C.read a) (C.read b)) :
    ∃ w ∈ enumerate l (limit l k a.length b.length), C.Intertwines a b w := by
  classical
  obtain ⟨w,hm,hw⟩ := shortest_conjugator hab
  let L := enumerate l (radius k a.length b.length)
  have he (i : Fin (w.length+1)) : ∃ x ∈ L, C.read x = C.traceAt b w i.val := by
    obtain ⟨x,hx,hx'⟩ := C.words (C.traceAt b w i.val)
    exact ⟨x,mem_enumerate hl (by
      rw [← show C.dist 1 (C.read x) = _ from hx,hx']
      exact h.trace_bound hw hm.1 _),hx'⟩
  choose q hq using fun i => List.exists_mem_iff_get.mp (he i)
  have hi : Function.Injective q := by
    intro i j hij
    apply hm.separate
    exact (hq i).symm.trans ((congrArg (C.read ∘ L.get) hij).trans (hq j))
  have hs := Fintype.card_le_of_injective q hi
  rw [Fintype.card_fin,Fintype.card_fin] at hs
  exact ⟨w,mem_enumerate hl ((Nat.le_succ _).trans hs),hm.1⟩

end Parafree.Dehn.Cayley

/-!
## A finite integer matrix procedure for the conjugacy problem
-/

namespace Parafree.Dehn.Cayley

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
  {a b u v w : List (α × Bool)} {k : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {n : ℕ}

def product (M : α → Square n) (a : List α) := (a.map M).prod

def same (x y : Square n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (x i j = y i j)

theorem same_iff (x y : Square n) : same x y = true ↔ x = y := by
  simp only [same,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_iff]
  exact ⟨fun h => Matrix.ext h,fun h => by rw [h];simp⟩

/-- All parameters are finite data when the alphabet is finite.
The bound may grow doubly exponentially. -/
def conjugate (l : List α) (M : α → Square n) (k : ℕ) (a b : List α) : Bool :=
  (enumerate l (limit l k a.length b.length)).any fun w =>
    same (product M w * product M a) (product M b * product M w)

theorem product_read (f : G →* Square n) (C : Cayley G α) (u : List (α × Bool)) :
    product (f ∘ C.gen) u = f (C.read u) := by
  induction u with
  | nil => simp [product]
  | cons x u ih =>
    rw [read_cons,map_mul,← ih]
    rfl

theorem conjugate_spec (ht : C.ThinTriangles k) {l : List (α × Bool)}
    (hl : ∀ x, x ∈ l) {f : G →* Square n} (hf : Function.Injective f)
    (a b : List (α × Bool)) :
    conjugate l (f ∘ C.gen) k a b = true ↔ IsConj (C.read a) (C.read b) := by
  rw [conjugate,List.any_eq_true]
  simp only [same_iff,product_read,← map_mul,hf.eq_iff]
  constructor
  · rintro ⟨w,_,hw⟩
    exact isConj_iff.mpr ⟨C.read w,mul_inv_eq_iff_eq_mul.mpr hw⟩
  exact ht.bound hl

end Parafree.Dehn.Cayley

namespace Parafree

open Dehn

universe u

variable {G : Type u} [Group G] {r : ℕ}

def SolvableConjugacy (G : Type u) [Group G] : Prop :=
  ∃ (α : Type u) (_ : Finite α) (C : Cayley G α) (k n : ℕ)
    (l : List (α × Bool)) (M : (α × Bool) → Cayley.Square n),
    (∀ x, x ∈ l) ∧ ∀ a b, Cayley.conjugate l M k a b = true ↔ IsConj (C.read a) (C.read b)

theorem WordHyperbolic.solvable_conjugacy (h : WordHyperbolic G) (hl : IntegrallyLinear G) :
    SolvableConjugacy G := by
  classical
  obtain ⟨α,hα,C,k,ht⟩ := h.thin_triangles
  obtain ⟨n,f,hf⟩ := hl
  let ρ := (Units.coeHom (Cayley.Square n)).comp f
  have hr : Function.Injective ρ := fun _ _ he => hf (Units.ext he)
  let _ := Fintype.ofFinite α
  let l := (Finset.univ : Finset (α × Bool)).toList
  have ha (x) : x ∈ l := by simp [l]
  exact ⟨α,hα,C,k,n,l,ρ ∘ C.gen,ha,Cayley.conjugate_spec ht ha hr⟩

theorem IsParafree.solvable_conjugacy [Group.FG G] (h : IsParafree G r) :
    SolvableConjugacy G := by
  obtain ⟨hh,_,n,_,f,hf⟩ := (h.free_quotients.corollaryB1 h.1).2 inferInstance
  exact hh.solvable_conjugacy ⟨n,f,hf⟩

end Parafree
