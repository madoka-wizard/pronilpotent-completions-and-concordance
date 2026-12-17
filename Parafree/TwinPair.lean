module

public import Parafree.TwinShort
import Lean.Elab.Tactic.Omega

/-!
# Absence of long free-factor segments gives bounded turns
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


def Long (r : ℕ) (x y : T.P.B) : Prop :=
  ∃ s a b, T.Bet s x a y ∧ T.Bet s x b y ∧
    a⁻¹*b ∈ T.J s ∧ r ≤ T.dist s a b

variable {T} {m₁ : ℕ} {D : Set T.P.B}

theorem long_of_near (h : a⁻¹*b ∈ T.J s)
    (hp : T.Bet s x p y) (hq : T.Bet s x q y)
    (ha : T.dist s a p ≤ n) (hb : T.dist s b q ≤ n)
    (he : n+1 + r + (n+1) ≤ T.dist s a b) : T.Long r x y := by
  let u := T.point s a b (n+1)
  let v := T.point s a b (n+1+r)
  have hu := T.point_bet s a b (n+1)
  have hv := T.point_bet s a b (n+1+r)
  have h₁ : T.dist s a u = n+1 := T.point_dist (by omega)
  have h₂ : T.dist s a v = n+1+r := T.point_dist (by omega)
  have h₃ : T.dist s a b = T.dist s a u + T.dist s b u := by
    rw [T.dist_symm s b u];exact hu.add
  have h₄ : T.dist s a b = T.dist s a v + T.dist s b v := by
    rw [T.dist_symm s b v];exact hv.add
  have hu' : T.Bet s p u q := hu.deep (by change _ < T.dist s a u;omega)
    (by change _ < T.dist s b u;omega)
  have hv' : T.Bet s p v q := hv.deep (by change _ < T.dist s a v;omega)
    (by change _ < T.dist s b v;omega)
  refine ⟨s,u,v,hp.convex hq hu',hp.convex hq hv',?_,?_⟩
  · have hh := (T.J s).mul_mem ((T.J s).inv_mem (T.j_convex h hu)) (T.j_convex h hv)
    rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at hh
  have hh : T.dist s a v = T.dist s a u + T.dist s u v := hu.metric hv
    (by change T.dist s a u ≤ T.dist s a v;omega)
  omega

theorem Scale.no_long (h : T.Scale k) (hn : ¬T.Long r x y)
    (hd : ∀ a ∈ D, ∀ t, T.dist t 1 a ≤ n)
    (hp : T.Bet s x p y) (hq : T.Bet s x q y) (he : T.Bend D t p q) :
    T.dist s p q ≤ (n + (n+k*k+1 + r + (n+k*k+1)) + n) * k := by
  obtain ⟨a,b,ha,h₁,h₂⟩ := he.around (fun a e => hd a e t)
  obtain ⟨u,hu,hu'⟩ := h.near t hp
  obtain ⟨v,hv,hv'⟩ := h.near t hq
  have h₃ : T.dist t a u ≤ n+k*k := (T.triangle t a p u).trans (Nat.add_le_add (show T.dist t a p ≤ n by rw [T.dist_symm];exact h₁) (hu' t))
  have h₄ : T.dist t b v ≤ n+k*k := (T.triangle t b q v).trans (Nat.add_le_add (show T.dist t b q ≤ n by rw [T.dist_symm];exact h₂) (hv' t))
  have hh : T.dist t a b < n+k*k+1 + r + (n+k*k+1) :=
    Nat.lt_of_not_ge (fun e => hn (long_of_near ha hu hv h₃ h₄ e))
  apply h.ball s (t := t)
  have h₅ := T.triangle t p a q
  have h₆ := T.triangle t a b q
  rw [T.dist_symm t q b] at h₂
  omega

end Parafree.Coherence.Twin

end

/-!
## Where the two geodesics at a junction can overlap
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


variable {T} {w : T.P.B} {u : Bool}

theorem Scale.overlap_bound (h : T.Scale k) (hm : T.Bet t x y z)
    (hp : T.Bet s x p y) (hq : T.Bet s y p z) : T.dist s y p ≤ k*k := by
  obtain ⟨w,hw,hh⟩ := h.near s hm
  rcases hw.slim p with he|he
  · exact ((hp.inside he).sym.le).trans (hh s)
  exact ((hq.sym.inside he.sym).sym.le).trans (hh s)

theorem Scale.across (h : T.Scale k) (hm : T.Bet t x y z)
    (ha : T.Bet s x a y) (hb : T.Bet u y b z)
    (hq : T.Bet s a q y) (hd : k*k+k*k < T.dist s y q) :
    T.Bet s a q b := by
  obtain ⟨c,hc,he⟩ := h.near s hb
  have hh := ha.last hq
  apply (hq.slim b).resolve_right
  intro hi
  obtain ⟨r,h₁,h₂,h₃⟩ := T.median s y b c
  rcases le_total (T.dist s y q) (T.dist s y r) with hu|hu
  · have hh' := hc.first (h₃.first (hi.sym.order h₁ hu))
    have := h.overlap_bound hm hh hh'
    omega
  have hr := h₁.order hi.sym hu
  have h₄ := h.overlap_bound hm (hh.sym.first hr).sym (hc.first h₃)
  have h₅ := hr.add
  have h₆ := (hi.sym.inside hr).le
  have h₇ := h₂.le.trans (he s)
  rw [T.dist_symm s b r] at h₇
  omega

end Parafree.Coherence.Twin

end

/-!
## Interior oriented edges with controlled approaches
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


/-- The undirected edge with positive origin a and colour i lies on this interval. -/
def Via (s : Bool) (x y a : T.P.B) (i : T.P.X) : Prop :=
  T.Bet s x a y ∧ T.Bet s x (a * T.basis s i) y

/-- On the way from a to y there is a point q strictly separated from y.
Extending past q cannot create a turn through a coset of the opposite factor. -/
def Shield (D : Set T.P.B) (k : ℕ) (s : Bool) (a y : T.P.B) : Prop :=
  ∃ q, T.Bet s a q y ∧ k*k+k*k < T.dist s y q ∧
    ∀ z, T.Bet s a q z → ¬ T.Bend D (!s) a z

structure Guarded (D : Set T.P.B) (k : ℕ) (s : Bool) (x y a : T.P.B) : Prop where
  via : ∃ i, T.Via s x y a i
  start : T.Shield D k s a x
  finish : T.Shield D k s a y

variable {T} {D : Set T.P.B} {u : Bool}

theorem Via.sym (e : T.Via s x y a i) : T.Via s y x a i := ⟨e.1.sym,e.2.sym⟩

theorem Shield.depth (h : T.Shield D k s a y) : k*k+k*k < T.dist s y a := by
  obtain ⟨_,hq,hl,_⟩ := h
  exact hl.trans_le hq.sym.le

theorem Guarded.sym (h : T.Guarded D k s x y a) : T.Guarded D k s y x a :=
  ⟨h.via.imp fun _ he => he.sym,h.finish,h.start⟩

theorem Guarded.bet (h : T.Guarded D k s x y a) : T.Bet s x a y :=
  h.via.choose_spec.1

theorem Guarded.away (h : T.Guarded D k s x y a) (hc : T.Scale k)
    (hm : T.Bet t x y z) : ¬T.Bet s y a z := by
  intro he
  have hh := hc.overlap_bound hm h.bet he
  have := h.finish.depth
  omega

theorem Guarded.apart (h : T.Guarded D k s x y a) (hc : T.Scale k)
    (hm : T.Bet t x y z) (hb : T.Bet u y b z) : ¬T.Bend D (!s) a b := by
  obtain ⟨q,hq,hl,hh⟩ := h.finish
  exact hh b (hc.across hm h.bet hb hq hl)

theorem at_edge (hn : n+1 ≤ T.dist s x y) :
    ∃ a i, T.Via s x y a i ∧ n ≤ T.dist s x a ∧ T.dist s x a ≤ n+1 := by
  have hh := T.point_gap (show n ≤ n+1 by omega) hn
  have he : T.dist s (T.point s x y n) (T.point s x y (n+1)) = 1 := by omega
  have h₁ := T.point_bet s x y n
  have h₂ := T.point_bet s x y (n+1)
  have h₃ := T.point_dist (show n ≤ T.dist s x y by omega)
  have h₄ := T.point_dist hn
  rcases T.adj_iff he with ⟨i,hi⟩|⟨i,hi⟩
  · exact ⟨_,i,⟨h₁,hi ▸ h₂⟩,h₃.ge,by omega⟩
  exact ⟨_,i,⟨h₂,hi ▸ h₁⟩,by omega,h₄.le⟩

end Parafree.Coherence.Twin

end

/-!
## A length bound for pieces of a turn lying in a given interval
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


def ShortArc (D : Set T.P.B) (s : Bool) (n : ℕ) (u v : T.P.B) : Prop :=
  ∀ p q z, T.Bet s u p v → T.Bet s u q v → T.Bet s p q z →
    T.Bend D (!s) p z → T.dist s p q ≤ n

variable {T} {D : Set T.P.B} {u v : T.P.B}

theorem ShortArc.sym (h : T.ShortArc D s n u v) : T.ShortArc D s n v u :=
  fun p q z hp hq => h p q z hp.sym hq.sym

theorem ShortArc.pair (h : T.ShortArc D s n u v)
    (ha : T.Bet s u a v) (hb : T.Bet s u b v) (he : n+n < T.dist s a b) :
    ¬T.Twice D (!s) a b := by
  rintro ⟨z,hx,hy⟩
  obtain ⟨p,hp,hq,hr⟩ := T.median s a z b
  have hh := ha.convex hb hr
  have h₁ := h _ _ _ ha hh hp hx
  have h₂ := h _ _ _ hb hh hq.sym hy
  rw [T.dist_symm s b p] at h₂
  have := hr.add
  omega

theorem ShortArc.shield (h : T.ShortArc D s n u v)
    (hx : T.Bet s x u v) (ha : T.Bet s u a v)
    (hd : n + 1 + k*k + k*k < T.dist s u a) :
    T.Shield D k s a x := by
  have hu := hx.sym.inside ha.sym
  have he : n+1 ≤ T.dist s a u := by rw [T.dist_symm];omega
  obtain ⟨p,hp,he⟩ := T.choose_point he
  refine ⟨p,hu.first hp,?_,?_⟩
  · have hh := (hu.inside hp).le
    rw [T.dist_symm s x p]
    have h₁ := hp.add
    rw [T.dist_symm s u a] at hd
    omega
  intro z hz hb
  have := h _ _ _ ha (ha.first hp.sym) hz hb
  omega

theorem ShortArc.guard (h : T.ShortArc D s n u v)
    (hu : T.Bet s x u y) (hv : T.Bet s x v y)
    (hi : T.dist s x u ≤ T.dist s x v)
    (e : T.Via s u v a i)
    (h₁ : n + 1 + k*k + k*k < T.dist s u a)
    (h₂ : n + 1 + k*k + k*k < T.dist s v a) :
    T.Guarded D k s x y a :=
  ⟨⟨i,hu.convex hv e.1,hu.convex hv e.2⟩,h.shield (hu.order hv hi) e.1 h₁,
    h.sym.shield (hv.inside (hu.order hv hi)).sym e.1.sym h₂⟩

end Parafree.Coherence.Twin

end

/-!
## Uniform bounds from the intersection of opposite factors
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


def reach (k n : ℕ) := n + k*k + k*k + 2
def spanLen (k n : ℕ) := 10 * reach k n

variable {T} {D E : Set T.P.B}

theorem j_between (h : x⁻¹*y ∈ T.J s) (hp : T.Bet s x p y) (hq : T.Bet s x q y) :
    p⁻¹*q ∈ T.J s := by
  have hh := (T.J s).mul_mem ((T.J s).inv_mem (T.j_convex h hp)) (T.j_convex h hq)
  rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at hh

theorem Scale.arc_enlarge (h : T.Scale k) (hd : D.Finite) :
    ∃ E : Set T.P.B, E.Finite ∧
      ∀ s t p q z, T.Bet s p q z → T.Bend D t p z → T.Bend E t p q := by
  obtain ⟨r,hr⟩ := h.bound_set D hd
  refine ⟨⋃ s : Bool, T.ball s 1 (r+k*k),Set.finite_iUnion (fun s => T.finite_ball s _ _),?_⟩
  intro s t p q z hq hz
  exact (h.subbend (hr s) hz (T.bet_start s _ _) hq).mono
    (Set.subset_iUnion (fun t => T.ball t 1 (r+k*k)) s)

theorem Scale.limits (h : T.Scale k) (hd : D.Finite) :
    ∃ n r, (∀ s x y, x⁻¹*y ∈ T.J s → T.ShortArc D s n x y) ∧
      ∀ s x y, ¬ T.Long (spanLen k n) x y → T.ShortArc D s r x y := by
  obtain ⟨E,he,hu⟩ := h.arc_enlarge hd
  obtain ⟨n,hn⟩ := h.single_bound he
  obtain ⟨b,hb⟩ := h.bound_set E he
  let c := b+k*k+1
  refine ⟨n,(b + (c + spanLen k n + c) + b) * k,?_,?_⟩
  · intro s x y hx p q z hp hq hz hb
    exact hn s s p q (j_between hx hp hq) (hu _ _ _ _ _ hz hb)
  intro s x y hx p q z hp hq hz h₁
  exact h.no_long hx (fun a ha t => hb t a ha) hp hq (hu _ _ _ _ _ hz h₁)

end Parafree.Coherence.Twin

end

/-!
## A pair of guarded centres in either case
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


/-- For a homogeneous piece use one type. Otherwise use both types. -/
def Selected (D : Set T.P.B) (k : ℕ) (x y : T.P.B) : Prop :=
  (∃ s a b, T.Guarded D k s x y a ∧ T.Guarded D k s x y b ∧
    ¬T.Twice D (!s) a b ∧ a⁻¹*b ∈ T.J s) ∨
  (∀ s, ∃ a b, T.Guarded D k s x y a ∧ T.Guarded D k s x y b ∧
    ¬T.Twice D (!s) a b)

variable {T} {D : Set T.P.B} {u v : T.P.B}

theorem ShortArc.pair_ordered (h : T.ShortArc D s n u v)
    (hu : T.Bet s x u y) (hv : T.Bet s x v y)
    (hi : T.dist s x u ≤ T.dist s x v) (hd : spanLen k n ≤ T.dist s u v) :
    ∃ a b, T.Guarded D k s x y a ∧ T.Guarded D k s x y b ∧
      ¬T.Twice D (!s) a b ∧ T.Bet s u a v ∧ T.Bet s u b v := by
  let m := reach k n
  have hm : m = n+k*k+k*k+2 := rfl
  change 10*m ≤ T.dist s u v at hd
  obtain ⟨a,i,ha,h₁,h₂⟩ := at_edge (show 3*m+1 ≤ T.dist s u v by omega)
  obtain ⟨b,j,hb,h₃,h₄⟩ := at_edge (show 7*m+1 ≤ T.dist s u v by omega)
  have he := ha.1.add
  have hf := hb.1.add
  have hi' := T.triangle s u a b
  exact ⟨a,b,h.guard hu hv hi ha (by omega) (by rw [T.dist_symm];omega),
    h.guard hu hv hi hb (by omega) (by rw [T.dist_symm];omega),
    h.pair ha.1 hb.1 (by omega),ha.1,hb.1⟩

theorem ShortArc.select (h : T.ShortArc D s n u v)
    (hu : T.Bet s x u y) (hv : T.Bet s x v y)
    (hj : u⁻¹*v ∈ T.J s) (hd : spanLen k n ≤ T.dist s u v) : T.Selected D k x y := by
  apply Or.inl
  rcases le_total (T.dist s x u) (T.dist s x v) with hi|hi
  · obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ := h.pair_ordered hu hv hi hd
    exact ⟨s,a,b,ha,hb,he,j_between hj h₁ h₂⟩
  rw [T.dist_symm] at hd
  obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ := h.sym.pair_ordered hv hu hi hd
  exact ⟨s,a,b,ha,hb,he,j_between hj h₁.sym h₂.sym⟩

theorem Scale.selection (h : T.Scale k) (hd : D.Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ t x y, N ≤ T.dist t x y → T.Selected D k x y := by
  obtain ⟨n,r,hj,hg⟩ := h.limits hd
  refine ⟨spanLen k r * k + 1,by omega,?_⟩
  intro t x y hn
  by_cases hh : T.Long (spanLen k n) x y
  · obtain ⟨s,u,v,hu,hv,he,hk⟩ := hh
    exact (hj _ _ _ he).select hu hv he hk
  right
  intro s
  have hs : spanLen k r ≤ T.dist s x y := by
    by_contra! h'
    have h₁ := (h.change t s x y).trans (Nat.mul_le_mul_right k h'.le)
    omega
  obtain ⟨a,b,ha,hb,he,_⟩ := (hg s x y hh).pair_ordered (T.bet_start s _ _)
    (T.bet_end s _ _) (by simp) hs
  exact ⟨a,b,ha,hb,he⟩

end Parafree.Coherence.Twin

end
