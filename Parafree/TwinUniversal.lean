module

public import Parafree.TwinLayer
import Lean.Elab.Tactic.Omega

/-!
# Projection on a free factor in its own tree
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {a b c d u v x y p z : T.P.B} {n i j k : ℕ}

structure Projection (s : Bool) (b u : T.P.B) : Prop where
  mem : u ∈ T.J s
  gate : ∀ a ∈ T.J s, T.Bet s a u b

theorem project (s : Bool) (b : T.P.B) : ∃ u, T.Projection s b u := by
  have he : ∃ d : ℕ, ∃ u ∈ T.J s, T.dist s b u = d := ⟨_,1,Subgroup.one_mem _,rfl⟩
  obtain ⟨u,hu,hd⟩ := Nat.find_spec he
  refine ⟨u,hu,?_⟩
  intro a ha
  obtain ⟨p,hp,hq,hr⟩ := T.median s b u a
  have hh := (T.J s).mul_mem hu
    (T.j_convex ((T.J s).mul_mem ((T.J s).inv_mem hu) ha) hq)
  rw [mul_inv_cancel_left] at hh
  have hm : Nat.find he ≤ T.dist s b p := Nat.find_min' he ⟨p,hh,rfl⟩
  have hv := hp.add
  have ep : p = u := T.dist_zero (s := s) (by omega)
  rw [← ep]
  exact hr.sym

variable {T}

theorem Projection.bet (h : T.Projection s b u) : T.Bet s 1 u b :=
  h.gate _ (Subgroup.one_mem _)

theorem Projection.lower (h : T.Projection s b u) (hp : T.Bet s u p b)
    (ha : a ∈ T.J s) : T.dist s u p ≤ T.dist s a p := by
  have hh := (h.gate _ ha).sym.inside hp.sym
  rw [T.dist_symm s u p,T.dist_symm s a p]
  exact hh.le

theorem Projection.delta (h : T.Projection s b u) (hb : b ∉ T.J s) : u⁻¹*b ∉ T.J s := by
  intro he
  have := (T.J s).mul_mem h.mem he
  rw [mul_inv_cancel_left] at this
  exact hb this

theorem Projection.home {F : Stage G} (h : T.Projection s b u)
    (he : T.base F b ∈ T.home F s) : T.base F (u⁻¹*b) ∈ T.home F s := by
  rw [map_mul,map_inv]
  exact (T.home F s).mul_mem ((T.home F s).inv_mem (T.mem_home h.mem)) he

end Parafree.Coherence.Twin

end

/-!
## Escaping the displacement set within the range of the finite tests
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

theorem Rules.tail_length (H : P.Rules h n) (hu : T.Projection s b u)
    (hb : b ∉ T.J s) (he : T.base F b ∈ T.home F s) :
    n+n+n+n ≤ T.dist s u b := by
  by_contra! h'
  apply hu.delta hb
  apply H.sep s _ _ (hu.home he)
  rw [← T.dist_move s u,mul_one,mul_inv_cancel_left]
  exact h'.le.trans (by unfold radius;omega)

theorem Rules.outside (H : P.Rules h n) (hu : T.Projection s b u)
    (hp : T.Bet s u v b) (hd : n ≤ T.dist s u v)
    (hv : T.dist s a v ≤ h*h) : ¬T.Tube P.D s (u⁻¹*a) := by
  rintro ⟨c,hc,d,hd',e⟩
  have hh := hu.lower hp ((T.J s).mul_mem hu.mem hc)
  have he : T.dist s (u*c) a = T.dist s 1 d := by
    have h₁ := T.dist_move s (u*c) 1 d
    rwa [mul_one,mul_assoc,e,mul_inv_cancel_left] at h₁
  have h₁ := T.triangle s (u*c) a v
  have h₂ := H.size s d hd'
  omega

theorem Rules.suffix (H : P.Rules h n) (hu : T.Projection s b u)
    (hm : ∀ p, T.Bet s c p d → T.Bet s u p b ∧ n ≤ T.dist s u p ∧ T.dist s u p ≤ n+n+n)
    (ha : T.Bet t c a d) :
    T.Recall K F P.D (u⁻¹*a) ∧ ¬T.Tube P.D s (u⁻¹*a) := by
  obtain ⟨v,hv,he⟩ := H.scale.near s ha
  obtain ⟨hp,hl,hr⟩ := hm _ hv
  refine ⟨H.memory s _ ?_,H.outside hu hp hl (he s)⟩
  rw [← T.dist_move s u,mul_one,mul_inv_cancel_left]
  have hh := he s
  rw [T.dist_symm] at hh
  have := T.triangle s u v a
  unfold radius
  omega

end Parafree.Coherence.Twin.Stencil

end

/-!
## Finding a separating wall outside the stable carrier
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

theorem Rules.escape_label (H : P.Rules h n) (x : F.Q) (hu : u ∈ T.J s)
    (hr : T.Recall K F P.D (u⁻¹*a)) (ho : ¬T.Tube P.D s (u⁻¹*a))
    (hl : e.lab = T.ink F (x*T.base F a) t i) :
    e.lab ∉ P.cloud x s ∧ ¬P.graph.adj (T.red F x s) e.lab ∧
      P.graph.Clique (P.graph.link (T.red F x s) ∩ P.graph.link e.lab) := by
  let y := x*T.base F u
  have hc : T.coset F s x y := by
    change x⁻¹*(x*T.base F u) ∈ T.home F s
    rw [inv_mul_cancel_left]
    exact T.mem_home hu
  have hh : T.red F x s = T.red F y s := congrArg Sum.inl (T.port_same.mpr hc)
  have he : x*T.base F a = y*T.base F (u⁻¹*a) := by
    dsimp only [y]
    rw [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]
  rw [P.cloud_equal hc,hh,hl,he]
  exact ⟨P.off_cloud hr ho y t i,P.off_red hr ho y t i,P.off_clique H.shape hr ho y t i⟩

theorem Rules.escape (H : P.Rules h n) (x : F.Q) (s : Bool) (b : T.P.B)
    (hb : b ∉ T.J s) (he : T.base F b ∈ T.home F s) :
    ∃ e ∈ P.graph.cuts 1 (P.thread.run x b),
      e.lab ∉ P.cloud x s ∧ ¬P.graph.adj (T.red F x s) e.lab ∧
      P.graph.Clique (P.graph.link (T.red F x s) ∩ P.graph.link e.lab) := by
  obtain ⟨u,hu⟩ := T.project s b
  have hd := H.tail_length hu hb he
  have hh := hu.bet.add
  let C := T.subdivide H.pos (show n ≤ T.dist s 1 b by omega)
  obtain ⟨j,hj,hf⟩ := C.follow hu.bet hd
  obtain ⟨e,hl⟩ := (H.barrier x (C.leg hj).1 (C.leg hj).2).exists_mem
  have hm := H.persist x C hj hl
  rw [P.thread.one] at hm
  obtain ⟨_,t,a,i,ha,hl⟩ := hl
  obtain ⟨hr,ho⟩ := H.suffix hu hf ha.bet
  exact ⟨e,hm,H.escape_label x hu.mem hr ho hl⟩

end Parafree.Coherence.Twin.Stencil

end

/-!
## The horizontal grid and the resulting finite special model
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

def Rules.grid (H : P.Rules h n) (hr : P.Bound n r) : P.Grid where
  line := P.thread.run
  mul := P.thread_mul
  inside := H.toFits.inside
  inj x := (H.layer hr x).inj
  bound := layerBound (T.Ink F) r
  qc x := (H.layer hr x).qc
  attach := H.toFits.attach
  escape := H.escape

theorem Rules.special (H : P.Rules h n) : VirtuallyCompactSpecial G := by
  obtain ⟨r,hr⟩ := P.bounded n
  exact (H.grid hr).special

end Parafree.Coherence.Twin.Stencil

end

/-!
## Virtual compact specialness of a symmetric separated splitting
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


include T in
theorem special : VirtuallyCompactSpecial G := by
  obtain ⟨K,F,P,h,n,H⟩ := Stencil.supply T
  exact H.special

end Parafree.Coherence.Twin

end
