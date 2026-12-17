module

public import Parafree.TwinLabels
import Lean.Elab.Tactic.Omega

/-!
# Neighbourhoods of free-factor cosets in a finite layer
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


def zone (F : Stage G) (D : Set T.P.B) (s : Bool) (x y : F.Q) : Prop :=
  ∃ a ∈ T.J s, ∃ b ∈ D, x * T.base F (a*b) = y

def joint (F : Stage G) (D : Set T.P.B) (s : Bool) (x y : F.Q) : Prop :=
  ∃ z, T.zone F D s z x ∧ T.zone F D s z y

theorem zone_self {D : Set T.P.B} (hd : 1 ∈ D) (s : Bool) (x : F.Q) :
    T.zone F D s x x := ⟨1,Subgroup.one_mem _,1,hd,by rw [one_mul,map_one,mul_one]⟩

theorem zone_base {D : Set T.P.B} (ha : a ∈ D) (s : Bool) (x : F.Q) :
    T.zone F D s x (x*T.base F a) := ⟨1,Subgroup.one_mem _,a,ha,by rw [one_mul]⟩

variable {T} {D E : Set T.P.B}

theorem zone.same (h : T.zone F D s x y) : T.same F x y := by
  obtain ⟨a,_,b,_,h⟩ := h
  exact ⟨a*b,h⟩

theorem zone.slide (h : T.zone F D s y z) (hc : T.coset F s x y) :
    T.zone F D s x z := by
  obtain ⟨w,rfl⟩ := T.coset_iff.mp hc
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  exact ⟨_,(T.J s).mul_mem (show T.j s w ∈ T.J s from ⟨w,rfl⟩) ha,b,hb,
    by rw [mul_assoc (T.j s w),map_mul (T.base F) (T.j s w),mul_assoc]⟩

theorem zone.mono (h : T.zone F D s x y) (hd : D ⊆ E) : T.zone F E s x y := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨a,ha,b,hd hb,e⟩

theorem joint.same (h : T.joint F D s x y) : T.same F x y := by
  obtain ⟨_,ha,hb⟩ := h
  exact ha.same.sym.trans hb.same

theorem joint.sym (h : T.joint F D s x y) : T.joint F D s y x := by
  obtain ⟨z,hx,hy⟩ := h
  exact ⟨z,hy,hx⟩

theorem joint.expansion (h : T.joint F D s x y) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ T.J s, x*T.base F (a⁻¹*c*b) = y := by
  obtain ⟨z,⟨u,hu,a,ha,rfl⟩,⟨v,hv,b,hb,rfl⟩⟩ := h
  refine ⟨a,ha,b,hb,u⁻¹*v,(T.J s).mul_mem ((T.J s).inv_mem hu) hv,?_⟩
  rw [mul_assoc,← map_mul]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem zone.joint (h : T.zone F D s x y) (hd : 1 ∈ D) : T.joint F D s x y :=
  ⟨x,T.zone_self hd _ _,h⟩

end Parafree.Coherence.Twin

end

/-!
## Local rules for commuting two horizontal labels
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


structure Stencil (K F : Stage G) where
  clear : T.Clear F
  refines : F.Refines K
  D : Set T.P.B
  one : 1 ∈ D
  L : Set T.P.A
  sym : ∀ a ∈ L, a⁻¹ ∈ L
  small : ∀ s (x : F.Q) (a : T.P.A), T.joint F D (!s) x (x*T.base F (T.j s a)) →
    ∃ c ∈ L, T.base K (T.j s a) = T.base K (T.j s c)

namespace Stencil

variable {T} (P : T.Stencil K F)

def tiny (s : Bool) (x y : F.Q) : Prop :=
  ∃ a : T.P.A, x*T.base F (T.j s a) = y ∧
    ∃ c ∈ P.L, T.base K (T.j s a) = T.base K (T.j s c)

def touch (x : F.Q) (s : Bool) (y : F.Q) (t : Bool) : Prop :=
  (s = t ∧ (T.joint F P.D (!s) x y ∨ P.tiny s x y)) ∨
    (s ≠ t ∧ (T.zone F P.D s x y ∨ T.zone F P.D t y x))

variable {P}

theorem tiny.coset (h : P.tiny s x y) : T.coset F s x y := by
  obtain ⟨a,e,_⟩ := h
  exact T.coset_iff.mpr ⟨a,e⟩

theorem tiny.sym (h : P.tiny s x y) : P.tiny s y x := by
  obtain ⟨a,rfl,c,hc,he⟩ := h
  exact ⟨a⁻¹,by rw [map_inv,map_inv,mul_inv_cancel_right],c⁻¹,P.sym _ hc,
    by rw [map_inv,map_inv,map_inv,map_inv,he]⟩

theorem touch.same (h : P.touch x s y t) : T.same F x y := by
  rcases h with ⟨_,h|h⟩|⟨_,h|h⟩
  · exact h.same
  · exact T.same_of_coset h.coset
  · exact h.same
  exact h.same.sym

theorem touch.sym (h : P.touch x s y t) : P.touch y t x s := by
  rcases h with ⟨rfl,h|h⟩|⟨h,e⟩
  · exact Or.inl ⟨rfl,Or.inl h.sym⟩
  · exact Or.inl ⟨rfl,Or.inr h.sym⟩
  exact Or.inr ⟨Ne.symm h,e.elim Or.inr Or.inl⟩

theorem touch.diagonal (h : P.touch x s y s) :
    T.joint F P.D (!s) x y ∨ P.tiny s x y :=
  (h.resolve_right (fun k => k.1 rfl)).2

end Stencil

end Parafree.Coherence.Twin

end

/-!
## Transferring short displacements across a stable edge
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


theorem flip_eq (s : Bool) {u v : T.P.A} (K : Stage G)
    (he : T.base K (T.j (!s) u) = T.base K (T.j (!s) v)) :
    T.base K (T.j s u) = T.base K (T.j s v) := by
  apply mul_right_cancel (b := T.up K s)
  rw [T.up_rel,T.up_rel,he]

theorem tiny_of_joint (hs : T.coset F s x y)
    (hh : T.joint F P.D (!s) x y) : P.tiny s x y := by
  obtain ⟨a,rfl⟩ := T.coset_iff.mp hs
  exact ⟨a,rfl,P.small _ _ _ hh⟩

theorem flip_tiny {P : T.Stencil K F} (hs : T.coset F s x y)
    (hh : P.tiny (!s) (x*T.up F s) (y*T.up F s)) : P.tiny s x y := by
  obtain ⟨a,rfl⟩ := T.coset_iff.mp hs
  obtain ⟨b,hb,c,hc,e⟩ := hh
  rw [mul_assoc,mul_assoc,T.up_rel] at hb
  have he := T.refine_base P.refines (mul_left_cancel (mul_left_cancel hb.symm))
  exact ⟨a,rfl,c,hc,flip_eq s K (he.trans e)⟩

theorem align (hx : T.same F x y)
    (h : P.touch (x*T.up F s) (!s) (y*T.up F t) (!t)) :
    P.touch x s y t := by
  obtain ⟨rfl,hs⟩ := P.clear.common hx h.same
  refine Or.inl ⟨rfl,Or.inr (flip_tiny hs ?_)⟩
  rcases h.diagonal with h|h
  · refine P.tiny_of_joint ?_ h
    obtain ⟨a,rfl⟩ := T.coset_iff.mp hs
    apply T.coset_iff.mpr
    exact ⟨a,by rw [mul_assoc,mul_assoc,T.up_rel]⟩
  exact h

end Parafree.Coherence.Twin.Stencil

end

/-!
## No additional horizontal contacts arise from another layer
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


def Contact (l m : T.Ink F) : Prop :=
  ∃ x s i y t k, T.ink F x s i = l ∧ T.ink F y t k = m ∧ P.touch x s y t

theorem Contact.sym {P : T.Stencil K F} (h : P.Contact l m) : P.Contact m l := by
  obtain ⟨x,s,i,y,t,k,hx,hy,ht⟩ := h
  exact ⟨y,t,k,x,s,i,hy,hx,ht.sym⟩

theorem Contact.not_red {P : T.Stencil K F} (h : P.Contact l m) (x : F.Q) (s : Bool) :
    l ≠ T.red F x s := by
  obtain ⟨u,t,i,_,_,_,rfl,_⟩ := h
  exact T.ink_not_red _ _ _ _ _

theorem contact_iff (hs : T.same F x y) :
    P.Contact (T.ink F x s i) (T.ink F y t k) ↔ P.touch x s y t := by
  refine ⟨?_,fun h => ⟨x,s,i,y,t,k,rfl,rfl,h⟩⟩
  rintro ⟨u,a,o,v,b,r,hu,hv,ht⟩
  rcases T.ink_cases hu.symm with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · rcases T.ink_cases hv.symm with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact ht
    exact False.elim (P.clear.ne y _ (hs.sym.trans ht.same))
  rcases T.ink_cases hv.symm with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact False.elim (P.clear.ne x _ (hs.trans ht.same.sym))
  exact P.align hs ht

end Parafree.Coherence.Twin.Stencil

end

/-!
## The finite graph of permitted label commutations
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


def attach (l m : T.Ink F) : Prop :=
  ∃ p : T.Ports F, l = Sum.inl p ∧ T.owner F m = some p

def graph : Graph (T.Ink F) where
  adj l m := l ≠ m ∧ (attach l m ∨ attach m l ∨ P.Contact l m)
  sym := by
    rintro l m ⟨hn,h|h|h⟩
    · exact ⟨Ne.symm hn,Or.inr (Or.inl h)⟩
    · exact ⟨Ne.symm hn,Or.inl h⟩
    exact ⟨Ne.symm hn,Or.inr (Or.inr h.sym)⟩
  loopless := fun _ h => h.1 rfl

theorem red_iff :
    P.graph.adj (T.red F x s) m ↔ T.owner F m = some (T.port F x s) := by
  constructor
  · rintro ⟨_,⟨p,hp,hm⟩|⟨p,_,hm⟩|hh⟩
    · rw [show T.port F x s = p from Sum.inl.inj hp];exact hm
    · rw [T.owner_red] at hm
      contradiction
    exact False.elim (hh.not_red x s rfl)
  intro h
  refine ⟨?_,Or.inl ⟨_,rfl,h⟩⟩
  rintro rfl
  rw [T.owner_red] at h
  contradiction

theorem stable (x y : F.Q) (s t : Bool) :
    ¬ P.graph.adj (T.red F x s) (T.red F y t) := by
  rw [P.red_iff,T.owner_red]
  simp

theorem separate (h : T.red F x s ≠ T.red F y t) :
    P.graph.Clique (P.graph.link (T.red F x s) ∩ P.graph.link (T.red F y t)) := by
  intro l hl
  have he := (P.red_iff.mp hl.1).symm.trans (P.red_iff.mp hl.2)
  exact False.elim (h (congrArg Sum.inl (Option.some.inj he)))

theorem no_attach (x : F.Q) (s : Bool) (i : T.P.X) (l : T.Ink F) :
    ¬attach (T.ink F x s i) l := by
  rintro ⟨p,hp,_⟩
  cases i <;> simp [ink] at hp

theorem ink_iff (hs : T.same F x y) :
    P.graph.adj (T.ink F x s i) (T.ink F y t k) ↔
      T.ink F x s i ≠ T.ink F y t k ∧ P.touch x s y t := by
  change _ ∧ (attach _ _ ∨ attach _ _ ∨ P.Contact _ _) ↔ _
  rw [or_iff_right (no_attach _ _ _ _),or_iff_right (no_attach _ _ _ _),P.contact_iff hs]

end Parafree.Coherence.Twin.Stencil

end
