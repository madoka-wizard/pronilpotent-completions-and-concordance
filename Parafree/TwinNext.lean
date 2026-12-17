module

public import Parafree.TwinBounds
import Lean.Elab.Tactic.Omega

/-!
# Changing sides requires the specified edge in the tree of its colour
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

variable {P} {W : Set P.graph.Wall} {e : P.graph.Wall} {t₁ t₂ : Bool}

theorem Fits.side_eq (hc : P.Fits h)
    (hl : e.lab = T.ink F (x*T.base F u) s i)
    (ha : ∀ c, T.Via s a b c i → T.base F c = T.base F u → False) :
    P.graph.side (P.thread.run x a) e = P.graph.side (P.thread.run x b) e := by
  let U := {l : T.Ink F | l ≠ e.lab}
  have he : P.seg x a b ∈ P.graph.par U := by
    refine hc.seg_par s ?_ ?_
    · intro c k hv hh
      have hs : T.same F (x*T.base F c) (x*T.base F u) :=
        (show T.same F x (x*T.base F c) from ⟨_,rfl⟩).sym.trans ⟨_,rfl⟩
      obtain ⟨h₁,_,h₂⟩ := P.clear.ink hs (Eq.trans hh hl)
      subst k
      exact ha c hv (mul_left_cancel h₁)
    intro c l hh h₁
    exact P.cloud_avoids x s u c i ((Eq.trans h₁ hl) ▸ hh)
  apply (P.graph.not_cuts _ _ e).mp
  intro hh
  exact (show e.lab ≠ e.lab from cuts_par hh he) rfl

theorem Rules.side_eq (H : P.Rules h n)
    (hl : e.lab = T.ink F (x*T.base F u) s i)
    (hc : ∀ c, T.Bet s a c b → T.dist s c u ≤ radius h n)
    (ha : ¬T.Via s a b u i) :
    P.graph.side (P.thread.run x a) e = P.graph.side (P.thread.run x b) e := by
  apply H.toFits.side_eq hl
  intro c he hh
  obtain rfl := H.faithful s c u (hc _ he.1) hh
  exact ha he

theorem Rules.next_side (H : P.Rules h n) (hm : T.Bet t a b c)
    (hd : T.dist t a b ≤ n+n) (hf : T.dist t b c ≤ n+n)
    (hu : T.Guarded P.wide h s a b u) (hl : e.lab = T.ink F (x*T.base F u) s i) :
    P.graph.side (P.thread.run x b) e = P.graph.side (P.thread.run x c) e := by
  apply H.side_eq hl
  · intro v hv
    rw [T.dist_symm]
    exact H.across hd hf hu.bet hv
  exact fun hv => hu.away H.scale hm hv.1

end Parafree.Coherence.Twin.Stencil

end

/-!
## A wall witnessed by each traversed edge in the injectivity range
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

theorem Fits.hit (hc : P.Fits h) (x : F.Q) (s : Bool) (a : T.P.B) (i : T.P.X) :
    ∃ e ∈ P.graph.cuts (P.thread.run x a) (P.thread.run x (a*T.basis s i)),
      e.lab = T.ink F (x*T.base F a) s i := by
  let l := T.ink F (x*T.base F a) s i
  let p := P.thread.run x a
  let q := p * P.dash x (!s) a (a*T.basis s i)
  have he : P.thread.run x (a*T.basis s i) = q * P.graph.gen l := by
    have hh := congrArg (fun z => p*z) (hc.forward x s a i)
    change p * (p⁻¹ * P.thread.run x (a*T.basis s i)) =
      p * (P.dash x (!s) a (a*T.basis s i) * P.graph.gen l) at hh
    rwa [mul_inv_cancel_left,← mul_assoc] at hh
  rw [he]
  refine ⟨P.graph.wall q l,?_,rfl⟩
  have hh : p⁻¹*q ∈ P.graph.par (P.cloud (x*T.base F a) s) := by
    rw [show q = p * _ from rfl,inv_mul_cancel_left]
    exact hc.fog x s (hc.basis a s i)
  have hu := cuts_incident q l
  rcases P.graph.cuts_triangle q p _ hu with h₁|h₁
  · rw [P.graph.cuts_symm] at h₁
    exact False.elim (P.cloud_avoids x s a a i (cuts_par h₁ hh))
  exact h₁

theorem Rules.hit_ordered (H : P.Rules h n) (x : F.Q) (hd : T.dist t a b ≤ n+n)
    (hu : T.Via s a b u i) (ha : T.Bet s a u (u*T.basis s i))
    (hb : T.Bet s u (u*T.basis s i) b) :
    ∃ e ∈ P.graph.cuts (P.thread.run x a) (P.thread.run x b),
      e.lab = T.ink F (x*T.base F u) s i := by
  obtain ⟨e,he,hl⟩ := H.toFits.hit x s u i
  have h₁ := H.side_eq (a := a) (b := u) hl (fun c hc => H.same_interval hd (hu.1.first hc) hu.1)
    (no_first ha)
  have h₂ := H.side_eq (a := u*T.basis s i) (b := b) hl (fun c hc => H.same_interval hd (hu.2.last hc) hu.1)
    (no_last hb)
  exact ⟨e,fun hh => he ((h₁.symm.trans hh).trans h₂.symm),hl⟩

theorem Rules.hit (H : P.Rules h n) (x : F.Q) (hd : T.dist t a b ≤ n+n)
    (hu : T.Via s a b u i) :
    ∃ e ∈ P.graph.cuts (P.thread.run x a) (P.thread.run x b),
      e.lab = T.ink F (x*T.base F u) s i := by
  rcases hu.oriented with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact H.hit_ordered x hd hu ha hb
  rw [T.dist_symm] at hd
  rw [P.graph.cuts_symm]
  exact H.hit_ordered x hd hu.sym ha hb

end Parafree.Coherence.Twin.Stencil

end

/-!
## Selecting separating walls with a clique of common neighbours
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

def screen (P : T.Stencil K F) (h : ℕ) (x : F.Q) (a b : T.P.B) : Set P.graph.Wall :=
  {e | e ∈ P.graph.cuts (P.thread.run x a) (P.thread.run x b) ∧
    ∃ s u i, T.Guarded P.wide h s a b u ∧ e.lab = T.ink F (x*T.base F u) s i}

theorem Rules.chosen (H : P.Rules h n) (x : F.Q)
    (hd : T.dist t a b ≤ n+n) (hu : T.Guarded P.wide h s a b u) :
    P.Chosen (P.screen h x a b) x s u := by
  obtain ⟨i,hi⟩ := hu.via
  obtain ⟨e,he,hl⟩ := H.hit x hd hi
  exact ⟨e,⟨he,s,u,i,hu,hl⟩,i,hl⟩

theorem Rules.barrier (H : P.Rules h n) (x : F.Q)
    (hl : n ≤ T.dist t a b) (hd : T.dist t a b ≤ n+n) :
    P.graph.Barrier (P.screen h x a b) (P.thread.run x a) (P.thread.run x b) := by
  refine ⟨?_,fun _ e => e.1⟩
  have he : ∃ s u, T.Guarded P.wide h s a b u := by
    rcases H.select _ _ _ hl with ⟨s,u,_,hu,_⟩|hs
    · exact ⟨s,u,hu⟩
    obtain ⟨u,_,hu,_⟩ := hs t
    exact ⟨t,u,hu⟩
  obtain ⟨s,u,hu⟩ := he
  obtain ⟨e,he,_⟩ := H.chosen x hd hu
  exact ⟨e,he⟩

theorem Rules.far (H : P.Rules h n) (hd : T.dist t a b ≤ n+n)
    (hu : T.Guarded P.wide h s a b u) (hv : T.Guarded P.wide h s a b v)
    (he : ¬T.Twice P.wide (!s) u v) : P.Far s u v :=
  P.far (H.test _ _ _ (H.same_interval hd hu.bet hv.bet) _) he

theorem Rules.clique (H : P.Rules h n) (x : F.Q)
    (hl : n ≤ T.dist t a b) (hd : T.dist t a b ≤ n+n) :
    P.graph.Clique (P.graph.neighbours (floor T F x) (P.screen h x a b)) := by
  rcases H.select _ _ _ hl with ⟨s,u,v,hu,hv,he,hj⟩|hs
  · exact P.chosen_one (H.far hd hu hv he) hj (H.chosen x hd hu) (H.chosen x hd hv)
  apply P.chosen_both
  intro s
  obtain ⟨u,v,hu,hv,he⟩ := hs s
  exact ⟨_,_,H.far hd hu hv he,H.chosen x hd hu,H.chosen x hd hv⟩

end Parafree.Coherence.Twin.Stencil

end

/-!
## Consecutive screens satisfy the nesting criterion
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

theorem Rules.next (H : P.Rules h n) (x : F.Q) (hm : T.Bet t a b c)
    (hd : T.dist t a b ≤ n+n) (hf : T.dist t b c ≤ n+n) :
    P.graph.Next (P.screen h x a b) (P.screen h x b c)
      (P.thread.run x a) (P.thread.run x b) (P.thread.run x c) := by
  constructor
  · rintro e ⟨_,s,u,i,hu,hl⟩
    exact H.next_side hm hd hf hu hl
  · rintro e ⟨_,s,u,i,hu,hl⟩
    rw [T.dist_symm] at hd hf
    exact (H.next_side hm.sym hf hd hu.sym hl).symm
  rintro e ⟨_,s,u,i,hu,rfl'⟩ f ⟨_,s',v,j,hv,hl⟩
  rw [rfl',hl]
  exact P.apart x (H.test _ _ _ (H.corner hd hf hu.bet hv.bet))
    (hu.apart H.scale hm hv.bet) (hv.sym.apart H.scale hm.sym hu.bet.sym)

theorem Rules.small_ne (H : P.Rules h n) (x : F.Q)
    (hd : T.dist t a b ≤ n+n) (he : a ≠ b) : P.thread.run x a ≠ P.thread.run x b := by
  have hh : T.dist t a b ≠ 0 := fun h => he (T.dist_zero h)
  obtain ⟨u,i,hu,_⟩ := at_edge (show 0+1 ≤ T.dist t a b by omega)
  obtain ⟨e,he,_⟩ := H.hit x hd hu
  intro h
  exact he (congrArg (fun z => P.graph.side z e) h)

end Parafree.Coherence.Twin.Stencil

end
