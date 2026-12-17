module

public import Parafree.TwinSteps
import Lean.Elab.Tactic.Omega

/-!
# The finite tests needed for the chosen length scale
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

def breadth (h n : ℕ) := (n+n)*h
def radius (h n : ℕ) := breadth h n + breadth h n + (n+n+n+n) + h*h + h*h

structure Rules (h n : ℕ) : Prop extends P.Fits h where
  pos : 0 < n
  select : ∀ t a b, n ≤ T.dist t a b → T.Selected P.wide h a b
  test : ∀ t a b, T.dist t a b ≤ radius h n → ∀ s, T.Exact K P.wide s (a⁻¹*b)
  faithful : ∀ t a b, T.dist t a b ≤ radius h n → T.base F a = T.base F b → a = b
  sep : ∀ s a, T.dist s 1 a ≤ radius h n → T.base F a ∈ T.home F s → a ∈ T.J s
  memory : ∀ s a, T.dist s 1 a ≤ radius h n → T.Recall K F P.D a
  size : ∀ s a, a ∈ P.D → T.dist s 1 a + h*h < n
  shape : P.L = T.shortSet P.D

theorem breadth_le (h n : ℕ) : breadth h n + breadth h n ≤ radius h n := by
  unfold radius
  omega

theorem radius_le (h n : ℕ) : n+n+n+n + h*h ≤ radius h n := by
  unfold radius
  omega

def region (T : Twin G) (r : ℕ) := ⋃ s : Bool, T.ball s 1 r

theorem finite_region (T : Twin G) (r : ℕ) : (region T r).Finite :=
  Set.finite_iUnion (fun s => T.finite_ball s 1 r)

theorem in_region (he : T.dist s 1 a ≤ r) : a ∈ region T r :=
  Set.mem_iUnion.mpr ⟨s,he⟩

theorem delta_region (he : T.dist s a b ≤ r) : a⁻¹*b ∈ region T r :=
  Set.mem_iUnion.mpr ⟨s,(T.ball_delta _ _ _ _).mpr he⟩

end Parafree.Coherence.Twin.Stencil

end

/-!
## Simultaneous separation, injectivity and exactness of turns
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

open Stage

def Good (T : Twin G) (D : Set T.P.B) (K : Stage G) (g : T.P.B) : Prop :=
  (T.base K g = 1 → g = 1) ∧
  (∀ s, ∀ b ∈ T.J s, T.base K g = T.base K b → g ∈ T.J s) ∧
  (∀ s, T.Exact K D s g)

theorem coarse (T : Twin G) {D E : Set T.P.B} (hd : D.Finite) (he : E.Finite) :
    ∃ K : Stage G, ∀ g ∈ E, Good T D K g := by
  apply Eventually.get
  apply Eventually.all_set he
  intro g _
  exact (T.test_one g).both ((Eventually.all fun s => T.test_j s g).both
    (Eventually.all fun s => T.exact_at hd s g))

theorem good_eq {D : Set T.P.B} (h : Good T D K (a⁻¹*b))
    (hf : F.Refines K) (he : T.base F a = T.base F b) : a = b := by
  apply inv_mul_eq_one.mp
  apply h.1
  rw [map_mul,map_inv,T.refine_base hf he,inv_mul_cancel]

theorem good_j {D : Set T.P.B} (h : Good T D K a)
    (hf : F.Refines K) (he : T.base F a ∈ T.home F s) : a ∈ T.J s := by
  obtain ⟨b,hb,hb'⟩ := he
  exact h.2.1 s b hb (T.refine_base hf hb'.symm)

theorem make_rules (T : Twin G) {D : Set T.P.B} (hd : D.Finite) (ho : 1 ∈ D)
    (hc : T.Scale h) (hl : T.ball false 1 (margin h + margin h) ⊆ D)
    (hn : 0 < n) (hs : ∀ t a b, n ≤ T.dist t a b → T.Selected (T.expand D) h a b)
    (hu : ∀ s a, a ∈ D → T.dist s 1 a + h*h < n) :
    ∃ (K F : Stage G) (P : T.Stencil K F), P.Rules h n := by
  let E := region T (radius h n)
  have he : E.Finite := finite_region _ _
  obtain ⟨K,hK⟩ := coarse T (T.finite_expand hd) he
  obtain ⟨F,P,hD,hL,hr⟩ := T.choose_stencil K hd ho he
  have hw := width hD hL
  refine ⟨K,F,P,⟨hc,by rw [hD];exact hl⟩,hn,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hw];exact hs
  · intro t a b e
    rw [hw]
    exact (hK _ (delta_region e)).2.2
  · intro t a b e
    exact good_eq (hK _ (delta_region e)) P.refines
  · intro s a e
    exact good_j (hK _ (in_region e)) P.refines
  · intro s a e
    rw [hD];exact hr _ (in_region e)
  · rw [hD];exact hu
  rw [hD,hL]

end Parafree.Coherence.Twin.Stencil

end

/-!
## Selecting all constants and finite quotients in order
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

theorem supply (T : Twin G) :
    ∃ (K F : Stage G) (P : T.Stencil K F) (h n : ℕ), P.Rules h n := by
  obtain ⟨h,hc⟩ := T.scale
  let D := T.ball false 1 (margin h + margin h)
  have hd : D.Finite := T.finite_ball _ _ _
  have ho : 1 ∈ D := by
    change T.dist false 1 1 ≤ _
    simp
  obtain ⟨m,hm,hs⟩ := hc.selection (T.finite_expand hd)
  obtain ⟨d,hb⟩ := hc.bound_set D hd
  let n := m+d+h*h
  have hn : 0 < n := by unfold n;omega
  have ht : ∀ t a b, n ≤ T.dist t a b → T.Selected (T.expand D) h a b :=
    fun t a b he => hs t a b (le_trans (show m ≤ n by unfold n;omega) he)
  have hu : ∀ s a, a ∈ D → T.dist s 1 a + h*h < n := by
    intro s a ha
    have := hb s a ha
    unfold n
    omega
  obtain ⟨K,F,P,hr⟩ := make_rules T hd ho hc (Set.Subset.refl D) hn ht hu
  exact ⟨K,F,P,h,n,hr⟩

end Parafree.Coherence.Twin.Stencil

end

/-!
## Size of the configuration tested near one junction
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

theorem Rules.inner (H : P.Rules h n) (hd : T.dist t a b ≤ n+n)
    (hu : T.Bet s a u b) : T.dist s a u ≤ breadth h n :=
  hu.le.trans (H.scale.ball s hd)

theorem Rules.same_interval (H : P.Rules h n) (hd : T.dist t a b ≤ n+n)
    (hu : T.Bet s a u b) (hv : T.Bet s a v b) :
    T.dist s u v ≤ radius h n := by
  apply le_trans _ (breadth_le _ _)
  have h₁ := H.inner hd hu
  rw [T.dist_symm] at h₁
  exact (T.triangle s u a v).trans (Nat.add_le_add h₁ (H.inner hd hv))

theorem Rules.across (H : P.Rules h n) (hd : T.dist t a b ≤ n+n)
    (hf : T.dist t b c ≤ n+n) (hu : T.Bet s a u b) (hv : T.Bet s b v c) :
    T.dist s u v ≤ radius h n := by
  apply le_trans _ (breadth_le _ _)
  rw [T.dist_symm] at hd
  have h₁ := H.inner hd hu.sym
  rw [T.dist_symm] at h₁
  exact (T.triangle s u b v).trans (Nat.add_le_add h₁ (H.inner hf hv))

theorem Rules.side (H : P.Rules h n) (hd : T.dist t a b ≤ n+n)
    (hu : T.Bet s a u b) : T.dist t a u ≤ n+n+h*h := by
  obtain ⟨p,hp,he⟩ := H.scale.near t hu
  have hh := he t
  rw [T.dist_symm] at hh
  exact (T.triangle t a p u).trans (Nat.add_le_add (hp.le.trans hd) hh)

theorem Rules.corner (H : P.Rules h n) (hd : T.dist t a b ≤ n+n)
    (hf : T.dist t b c ≤ n+n) (hu : T.Bet t₁ a u b) (hv : T.Bet t₂ b v c) :
    T.dist t u v ≤ radius h n := by
  rw [T.dist_symm] at hd
  have h₁ := H.side hd hu.sym
  rw [T.dist_symm] at h₁
  have h₂ := H.side hf hv
  have h₃ := T.triangle t u b v
  unfold radius
  omega

end Parafree.Coherence.Twin.Stencil

end
