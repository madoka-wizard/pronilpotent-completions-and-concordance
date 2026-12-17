module

public import Parafree.TwinNext
import Lean.Elab.Tactic.Omega

/-!
# Subdivision into pieces of length between n and twice n
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {n d m i j k r : ℕ}

structure Chop (n d m : ℕ) : Prop where
  size : 0 < n
  pos : 0 < m
  lo : m*n ≤ d
  hi : d < m*n + n

theorem div_window (hn : 0 < n) (d : ℕ) :
    d / n * n ≤ d ∧ d < d / n * n + n := by
  have hh := Nat.div_add_mod d n
  rw [Nat.mul_comm n] at hh
  have := Nat.mod_lt d hn
  omega

theorem chop (hn : 0 < n) (hd : n ≤ d) : Chop n d (d/n) := by
  obtain ⟨hl,hu⟩ := div_window hn d
  refine ⟨hn,?_,hl,hu⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at hu
  omega

def cutAt (n d m i : ℕ) := if i < m then i*n else d

@[simp] theorem cut_stop (n d m : ℕ) : cutAt n d m m = d := if_neg (by omega)

theorem Chop.start (h : Chop n d m) : cutAt n d m 0 = 0 := by
  rw [cutAt,if_pos h.pos,zero_mul]

theorem Chop.bound (h : Chop n d m) (i : ℕ) : cutAt n d m i ≤ d := by
  unfold cutAt
  split
  · exact (Nat.mul_le_mul_right _ (by omega : i ≤ m)).trans h.lo
  exact le_rfl

theorem Chop.first (h : Chop n d m) (hi : i ≤ m) : i*n ≤ cutAt n d m i := by
  rcases hi.eq_or_lt with rfl|e
  · rw [cut_stop];exact h.lo
  rw [cutAt,if_pos e]

theorem Chop.le (h : Chop n d m) (hi : i ≤ j) (hj : j ≤ m) :
    cutAt n d m i ≤ cutAt n d m j := by
  rcases hi.eq_or_lt with rfl|e
  · exact le_rfl
  rw [cutAt,if_pos (e.trans_le hj)]
  exact (Nat.mul_le_mul_right n hi).trans (h.first hj)

theorem Chop.jump (h : Chop n d m) (hi : i < m) :
    cutAt n d m i + n ≤ cutAt n d m (i+1) ∧
    cutAt n d m (i+1) ≤ cutAt n d m i + (n+n) := by
  have h₁ := h.first (show i+1 ≤ m from hi)
  rw [Nat.succ_mul] at h₁
  rw [show cutAt n d m i = i*n from if_pos hi]
  refine ⟨h₁,?_⟩
  by_cases hh : i+1 < m
  · rw [cutAt,if_pos hh,Nat.succ_mul];omega
  have he : m = i+1 := by omega
  have hu := h.hi
  rw [he,Nat.succ_mul] at hu
  exact (h.bound _).trans (by omega)

end Parafree.Coherence.Twin

end

/-!
## Subdivision of a geodesic in the chosen free basis
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {a b c d u v x y p z : T.P.B} {n i j k : ℕ}

structure Track (s : Bool) (a b : T.P.B) (n : ℕ) where
  count : ℕ
  parts : Chop n (T.dist s a b) count

def subdivide (hn : 0 < n) (hd : n ≤ T.dist s a b) : T.Track s a b n :=
  ⟨_,chop hn hd⟩

namespace Track

variable {T} (C : T.Track s a b n)

def atLen (i : ℕ) := cutAt n (T.dist s a b) C.count i

def node (i : ℕ) := T.point s a b (C.atLen i)

@[simp] theorem start : C.node 0 = a := by rw [node,atLen,C.parts.start,T.point_zero]
@[simp] theorem stop : C.node C.count = b := by rw [node,atLen,cut_stop,T.point_end]

theorem bound (i : ℕ) : C.atLen i ≤ T.dist s a b := C.parts.bound i

theorem bet (i : ℕ) : T.Bet s a (C.node i) b := T.point_bet _ _ _ _

theorem len (i : ℕ) : T.dist s a (C.node i) = C.atLen i := T.point_dist (C.bound i)

theorem order (hi : i ≤ j) (hj : j ≤ C.count) : T.Bet s a (C.node i) (C.node j) :=
  T.point_order (C.parts.le hi hj) (C.bound _)

theorem leg (hi : i < C.count) :
    n ≤ T.dist s (C.node i) (C.node (i+1)) ∧ T.dist s (C.node i) (C.node (i+1)) ≤ n+n := by
  have hh := (C.order (show i ≤ i+1 by omega) hi).add
  rw [C.len,C.len] at hh
  have hj : C.atLen i + n ≤ C.atLen (i+1) ∧ C.atLen (i+1) ≤ C.atLen i + (n+n) :=
    C.parts.jump hi
  omega

theorem triple (hi : i+1 < C.count) :
    T.Bet s (C.node i) (C.node (i+1)) (C.node (i+2)) :=
  (C.order (show i+1 ≤ i+2 by omega) hi).inside
    (C.order (show i ≤ i+1 by omega) (by omega))

theorem middle (hi : i < C.count) (hp : T.Bet s (C.node i) p (C.node (i+1))) :
    T.Bet s a p b ∧ C.atLen i ≤ T.dist s a p ∧ T.dist s a p ≤ C.atLen (i+1) := by
  have hh := C.order (show i ≤ i+1 by omega) hi
  rw [← C.len,← C.len (i+1)]
  exact ⟨(C.bet i).convex (C.bet _) hp,(hh.sym.inside hp.sym).sym.le,(hh.last hp).le⟩

end Track

end Parafree.Coherence.Twin

end

/-!
## A whole piece just beyond the last point in the subgroup
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {a b c d u v x y p z : T.P.B} {n i j k : ℕ}

theorem Chop.follow (h : Chop n i j) (hk : k + (n+n+n+n) ≤ i) :
    ∃ r, r < j ∧ k+n ≤ cutAt n i j r ∧ cutAt n i j (r+1) ≤ k+(n+n+n) := by
  let m := k / n
  have he : m*n ≤ k ∧ k < m*n+n := div_window h.size k
  have hl : m+2+1 < j := by
    by_contra! h'
    have hh := Nat.mul_le_mul_right n h'
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul] at hh
    have := h.hi
    omega
  have h₁ : m+2 < j := by omega
  refine ⟨m+2,h₁,?_,?_⟩
  · rw [cutAt,if_pos h₁,Nat.succ_mul,Nat.succ_mul]
    omega
  rw [cutAt,if_pos hl,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
  omega

variable {T}

theorem Track.follow (C : T.Track s a b n) (hu : T.Bet s a u b)
    (hd : n+n+n+n ≤ T.dist s u b) :
    ∃ i, i < C.count ∧ ∀ p, T.Bet s (C.node i) p (C.node (i+1)) →
      T.Bet s u p b ∧ n ≤ T.dist s u p ∧ T.dist s u p ≤ n+n+n := by
  have hh := hu.add
  obtain ⟨i,hi,h₁,h₂⟩ := C.parts.follow
    (show T.dist s a u + (n+n+n+n) ≤ T.dist s a b by omega)
  change T.dist s a u + n ≤ C.atLen i at h₁
  change C.atLen (i+1) ≤ T.dist s a u + (n+n+n) at h₂
  refine ⟨i,hi,?_⟩
  intro p hp
  obtain ⟨he,h₃,h₄⟩ := C.middle hi hp
  have hv := hu.order he (by omega)
  have := hv.add
  exact ⟨he.inside hv,by omega,by omega⟩

end Parafree.Coherence.Twin

end

/-!
## Ordered walls for all long geodesics
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

def Bound (n r : ℕ) : Prop :=
  ∀ t x a b, T.dist t a b ≤ n+n →
    P.graph.gap (P.thread.run x a) (P.thread.run x b) ≤ r

theorem bounded (n : ℕ) : ∃ r, P.Bound n r := by
  let _ := (finite_region T (n+n)).to_subtype
  obtain ⟨r,hr⟩ := Graph.uniform (fun z : F.Q × ↥(region T (n+n)) =>
    P.graph.gap 1 (P.thread.run z.1 z.2.val))
  refine ⟨r,?_⟩
  intro t x a b h
  have hh : P.graph.gap 1 (P.thread.run (x*T.base F a) (a⁻¹*b)) ≤ r :=
    hr (x*T.base F a,⟨a⁻¹*b,delta_region h⟩)
  rw [← P.seg_base,mul_inv_cancel_left,seg,← gap_left (P.thread.run x a),
    mul_one,mul_inv_cancel_left] at hh
  exact hh

def points (x : F.Q) (C : T.Track t a b n) (i : ℕ) :=
  P.thread.run x (C.node i)

def walls (h : ℕ) (x : F.Q) (C : T.Track t a b n) (i : ℕ) :=
  P.screen h x (C.node i) (C.node (i+1))

variable {P}

theorem Rules.chain (H : P.Rules h n) (x : F.Q) (C : T.Track t a b n) :
    P.graph.Chain (P.points x C) (P.walls h x C) C.count := by
  constructor
  · intro i hi
    exact H.barrier x (C.leg hi).1 (C.leg hi).2
  intro i hi
  exact H.next x (C.triple hi) (C.leg (by omega : i < C.count)).2 (C.leg hi).2

theorem Rules.corridor (H : P.Rules h n) (hr : P.Bound n r) (x : F.Q)
    (C : T.Track t a b n) :
    P.graph.Corridor (floor T F x) r (P.points x C) (P.walls h x C) C.count where
  toChain := H.chain x C
  labels _i _ := mem_residue.mpr (H.toFits.seg_floor x _ _)
  link _i hi := H.clique x (C.leg hi).1 (C.leg hi).2
  bound _i hi := hr t x _ _ (C.leg hi).2

end Parafree.Coherence.Twin.Stencil

end

/-!
## Injectivity and quasiconvexity in every horizontal layer
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

variable {P} {W : Set P.graph.Wall} {e : P.graph.Wall} {t₁ t₂ : Bool}

theorem Rules.layer (H : P.Rules h n) (hr : P.Bound n r) (x : F.Q) :
    P.graph.Layer (P.thread.run x) r := by
  constructor
  intro a b he
  by_cases hh : n ≤ T.dist false a b
  · let C := T.subdivide H.pos hh
    exact Or.inr ⟨_,_,_,_,C.parts.pos,H.corridor hr x C,
      fun i _ => ⟨C.node i,rfl⟩,congrArg (P.thread.run x) C.start,
      congrArg (P.thread.run x) C.stop⟩
  have hd : T.dist false a b ≤ n+n := by omega
  exact Or.inl ⟨H.small_ne x hd he,hr _ x _ _ hd⟩

theorem Rules.persist (H : P.Rules h n) (x : F.Q) (C : T.Track t a b n)
    {j : ℕ} (hj : j < C.count) {e : P.graph.Wall}
    (he : e ∈ P.screen h x (C.node j) (C.node (j+1))) :
    e ∈ P.graph.cuts (P.thread.run x a) (P.thread.run x b) := by
  have hu := ((H.chain x C).cut hj).split he
  change e ∈ P.graph.cuts (P.thread.run x (C.node 0)) (P.thread.run x (C.node C.count)) at hu
  rwa [C.start,C.stop] at hu

end Parafree.Coherence.Twin.Stencil

end
