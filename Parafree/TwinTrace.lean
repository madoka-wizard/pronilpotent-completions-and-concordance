module

public import Parafree.TwinGraph
import Lean.Elab.Tactic.Omega

/-!
# Stable links and their description from either incident layer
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


theorem linked (x : F.Q) (s : Bool) (a : T.P.A) (i : T.I) :
    P.graph.adj (T.red F x s) (T.ink F (x*T.base F (T.j s a)) s (.inl i)) := by
  rw [P.red_iff,T.owner_ink,← T.port_j]

theorem links (h : P.graph.adj (T.red F x s) l) :
    ∃ (a : T.P.A) (i : T.I), l = T.ink F (x*T.base F (T.j s a)) s (.inl i) := by
  rw [P.red_iff] at h
  rcases l with p|⟨y,i⟩|⟨y,t,k⟩
  · simp [owner] at h
  · let z := y * (T.offset F s)⁻¹
    have hz : z * T.offset F s = y := inv_mul_cancel_right _ _
    have he : T.port F x s = T.port F z s := by
      unfold port
      rw [hz]
      exact (Option.some.inj h).symm
    obtain ⟨a,ha⟩ := T.coset_iff.mp (T.port_same.mp he)
    exact ⟨a,i,by rw [ha,ink,hz]⟩
  simp [owner] at h

theorem ink_link (hs : T.same F x y) (h : P.graph.adj (T.red F x s) (T.ink F y t i)) :
    s = t ∧ T.coset F s x y := by
  cases i with
  | inr i => simp [P.red_iff,owner,ink] at h
  | inl i =>
    rw [P.red_iff,T.owner_ink] at h
    exact P.clear.ports hs (Option.some.inj h.symm)

theorem port_orient (b : T.P.B) (h : T.red F x s = T.red F (x*T.base F b) t)
    (hc : T.Clear F) : s = t ∧ T.base F b ∈ T.home F s :=
  hc.fiber (Sum.inl.inj h)

end Parafree.Coherence.Twin.Stencil

end

/-!
## Lower and upper bounds on horizontal commutations
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


theorem adjacent (h : P.touch x s y t) (hn : T.ink F x s i ≠ T.ink F y t k) :
    P.graph.adj (T.ink F x s i) (T.ink F y t k) :=
  (P.ink_iff h.same).mpr ⟨hn,h⟩

theorem zone_adj (h : T.zone F P.D s x y) (hs : s ≠ t) (i k : T.P.X) :
    P.graph.adj (T.ink F x s i) (T.ink F y t k) :=
  P.adjacent (Or.inr ⟨hs,Or.inl h⟩) (fun e => hs (P.clear.ink h.same e).2.1)

theorem close_adj (ha : a ∈ P.D) (hs : s ≠ t) (x : F.Q) (i k : T.P.X) :
    P.graph.adj (T.ink F x s i) (T.ink F (x*T.base F a) t k) :=
  P.zone_adj (T.zone_base ha _ _) hs _ _

theorem local_adj (h : P.tiny s x y) (hn : T.ink F x s i ≠ T.ink F y s k) :
    P.graph.adj (T.ink F x s i) (T.ink F y s k) :=
  P.adjacent (Or.inl ⟨rfl,Or.inr h⟩) hn

theorem limits (hs : T.same F x y)
    (h : P.graph.adj (T.ink F x s i) (T.ink F y t k)) :
    T.joint F P.D (!s) x y ∨
    (s = t ∧ P.tiny s x y) ∨ (s ≠ t ∧ T.zone F P.D s x y) := by
  rcases (P.ink_iff hs).mp h with ⟨_,⟨he,h|h⟩|⟨he,h|h⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨he,h⟩)
  · exact Or.inr (Or.inr ⟨he,h⟩)
  have he' : t = (!s) := by cases s <;> cases t <;> simp_all
  rw [he'] at h
  exact Or.inl (h.joint P.one).sym

theorem off_link (hs : T.same F x y) (hm : ¬T.zone F P.D s x y)
    (h : P.graph.adj (T.ink F x s i) (T.ink F y t k)) :
    T.joint F P.D (!s) x y := by
  rcases P.limits hs h with h|⟨_,he⟩|⟨_,he⟩
  · exact h
  · exact False.elim (hm ((T.zone_self P.one s y).slide he.coset))
  exact False.elim (hm he)

end Parafree.Coherence.Twin.Stencil

end

/-!
## Correction subgroups and their commutation with horizontal links
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


def cloud (x : F.Q) (s : Bool) : Set (T.Ink F) :=
  {l | ∃ y, T.zone F P.D s x y ∧ ∃ i, l = T.ink F y (!s) i}

def floor (T : Twin G) (F : Stage G) (x : F.Q) : Set (T.Ink F) :=
  {l | ∃ y, T.same F x y ∧ ∃ t i, l = T.ink F y t i}

theorem mem_floor (a : T.P.B) (x : F.Q) (s : Bool) (i : T.P.X) :
    T.ink F (x*T.base F a) s i ∈ floor T F x :=
  ⟨_,⟨a,rfl⟩,s,i,rfl⟩

theorem floor_eq (hx : T.same F x y) : floor T F x = floor T F y := by
  ext l
  exact ⟨fun ⟨z,h,hz⟩ => ⟨z,hx.sym.trans h,hz⟩,fun ⟨z,h,hz⟩ => ⟨z,hx.trans h,hz⟩⟩

theorem floor_not_red (h : l ∈ floor T F x) (y : F.Q) (t : Bool) : l ≠ T.red F y t := by
  obtain ⟨z,_,u,i,rfl⟩ := h
  exact T.ink_not_red _ _ _ _ _

theorem cloud_sub (x : F.Q) (s : Bool) : P.cloud x s ⊆ floor T F x := by
  rintro _ ⟨y,h,i,rfl⟩
  exact ⟨y,h.same,!s,i,rfl⟩

theorem cloud_equal (he : T.coset F s x y) : P.cloud x s = P.cloud y s := by
  have he' := T.port_same.mp (T.port_same.mpr he).symm
  ext l
  exact ⟨fun ⟨z,h,hz⟩ => ⟨z,h.slide he',hz⟩,fun ⟨z,h,hz⟩ => ⟨z,h.slide he,hz⟩⟩

theorem cloud_clique (x : F.Q) (s : Bool) : P.graph.Clique (P.cloud x s) := by
  rintro _ ⟨y,h,i,rfl⟩ _ ⟨z,e,k,rfl⟩ hn
  refine P.adjacent ?_ hn
  exact Or.inl ⟨rfl,Or.inl (by rw [Bool.not_not];exact ⟨_,h,e⟩)⟩

theorem cloud_adj (hl : l ∈ P.cloud x s) (hm : m ∈ P.graph.link (T.red F x s)) :
    P.graph.adj l m := by
  obtain ⟨a,i,rfl⟩ := P.links hm
  obtain ⟨y,h,k,rfl⟩ := hl
  have he := T.port_same.mp (T.port_j F x s a).symm
  exact P.graph.sym (P.zone_adj (h.slide he) (by cases s <;> decide) _ _)

theorem port_floor (x : F.Q) (s : Bool) :
    P.graph.link (T.red F x s) ⊆ floor T F x := by
  intro m hm
  obtain ⟨a,i,rfl⟩ := P.links hm
  exact mem_floor _ _ _ _

end Parafree.Coherence.Twin.Stencil

end

/-!
## Geometric upper bounds using only the coarser quotient
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


def wide := P.D ∪ {x | ∃ s, ∃ a ∈ P.L, T.j s a = x}

theorem one_wide : 1 ∈ P.wide := Or.inl P.one

theorem zone_lower (x : F.Q) (h : T.zone F P.D s (x*T.base F a) (x*T.base F b)) :
    T.zone K P.wide s (T.base K a) (T.base K b) := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  rw [mul_assoc,← map_mul] at e
  exact ⟨u,hu,v,Or.inl hv,by rw [← map_mul];exact T.refine_base P.refines (mul_left_cancel e)⟩

theorem joint_lower (x : F.Q) (h : T.joint F P.D s (x*T.base F a) (x*T.base F b)) :
    T.joint K P.wide s (T.base K a) (T.base K b) := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨c,rfl⟩ := (show T.same F x (x*T.base F a) from ⟨a,rfl⟩).trans hz.same.sym
  exact ⟨_,P.zone_lower x hz,P.zone_lower x hz'⟩

theorem tiny_lower (x : F.Q)
    (h : P.tiny s (x*T.base F a) (x*T.base F b)) (t : Bool) :
    T.joint K P.wide t (T.base K a) (T.base K b) := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  rw [mul_assoc,← map_mul] at hu
  have he := T.refine_base P.refines (mul_left_cancel hu)
  rw [map_mul,e] at he
  rw [← he]
  exact (T.zone_base (show T.j s v ∈ P.wide from Or.inr ⟨s,v,hv,rfl⟩) _ _).joint P.one_wide

theorem spread (x : F.Q) (h : P.graph.adj (T.ink F (x*T.base F a) s i)
    (T.ink F (x*T.base F b) t k)) :
    T.joint K P.wide (!s) (T.base K a) (T.base K b) ∨
      (s ≠ t ∧ T.zone F P.D s (x*T.base F a) (x*T.base F b)) := by
  have hs : T.same F (x*T.base F a) (x*T.base F b) :=
    (show T.same F x (x*T.base F a) from ⟨a,rfl⟩).sym.trans ⟨b,rfl⟩
  rcases P.limits hs h with h|⟨_,h⟩|h
  · exact Or.inl (P.joint_lower x h)
  · exact Or.inl (P.tiny_lower x h _)
  exact Or.inr h

theorem spread_either (x : F.Q) (h : P.graph.adj (T.ink F (x*T.base F a) s i)
    (T.ink F (x*T.base F b) t k)) :
    T.joint K P.wide (!s) (T.base K a) (T.base K b) ∨
    T.joint K P.wide (!t) (T.base K a) (T.base K b) := by
  rcases P.spread x h with h|⟨e,h⟩
  · exact Or.inl h
  rw [show (!t) = s by cases s <;> cases t <;> simp_all]
  exact Or.inr ((P.zone_lower x h).joint P.one_wide)

end Parafree.Coherence.Twin.Stencil

end

/-!
## Two selected horizontal labels constrain every common neighbour
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


def Far (s : Bool) (a b : T.P.B) : Prop :=
  ∀ z : K.Q, T.joint K P.wide (!s) (T.base K a) z →
    ¬T.joint K P.wide (!s) (T.base K b) z

theorem floor_cases (x : F.Q) (hl : l ∈ floor T F x) :
    ∃ c t k, l = T.ink F (x*T.base F c) t k := by
  obtain ⟨z,⟨c,rfl⟩,s,i,rfl⟩ := hl
  exact ⟨c,s,i,rfl⟩

theorem common (x : F.Q) (hf : P.Far s a b) {j : T.P.X}
    (ha : P.graph.adj (T.ink F (x*T.base F a) s i) (T.ink F (x*T.base F c) t k))
    (hb : P.graph.adj (T.ink F (x*T.base F b) s j) (T.ink F (x*T.base F c) t k)) :
    s ≠ t ∧ (T.zone F P.D s (x*T.base F a) (x*T.base F c) ∨
      T.zone F P.D s (x*T.base F b) (x*T.base F c)) := by
  rcases P.spread x ha with he|⟨he,h⟩
  · rcases P.spread x hb with hu|⟨hu,h⟩
    · exact False.elim (hf _ he hu)
    exact ⟨hu,Or.inr h⟩
  exact ⟨he,Or.inl h⟩

variable {W : Set P.graph.Wall}

def Chosen (W : Set P.graph.Wall) (x : F.Q) (s : Bool) (a : T.P.B) : Prop :=
  ∃ h ∈ W, ∃ i, h.lab = T.ink F (x*T.base F a) s i

theorem adjacent_chosen (hl : l ∈ P.graph.neighbours (floor T F x) W)
    (ha : P.Chosen W x s a) :
    ∃ i, P.graph.adj (T.ink F (x*T.base F a) s i) l := by
  obtain ⟨h,hh,i,he⟩ := ha
  exact ⟨i,he ▸ P.graph.sym (hl.2 _ hh)⟩

theorem chosen_both (h : ∀ s, ∃ a b, P.Far s a b ∧ P.Chosen W x s a ∧ P.Chosen W x s b) :
    P.graph.Clique (P.graph.neighbours (floor T F x) W) := by
  intro l hl
  obtain ⟨c,t,k,rfl⟩ := floor_cases x hl.1
  obtain ⟨a,b,hf,ha,hb⟩ := h t
  obtain ⟨_,ha⟩ := P.adjacent_chosen hl ha
  obtain ⟨_,hb⟩ := P.adjacent_chosen hl hb
  exact False.elim ((P.common x hf ha hb).1 rfl)

theorem chosen_one (hf : P.Far s a b) (hu : a⁻¹*b ∈ T.J s)
    (ha : P.Chosen W x s a) (hb : P.Chosen W x s b) :
    P.graph.Clique (P.graph.neighbours (floor T F x) W) := by
  apply (P.cloud_clique (x*T.base F a) s).mono
  intro l hl
  obtain ⟨c,t,k,rfl⟩ := floor_cases x hl.1
  obtain ⟨_,ha'⟩ := P.adjacent_chosen hl ha
  obtain ⟨_,hb'⟩ := P.adjacent_chosen hl hb
  obtain ⟨hn,he⟩ := P.common x hf ha' hb'
  have ht : t = (!s) := by cases s <;> cases t <;> simp_all
  subst t
  refine ⟨_,?_,k,rfl⟩
  apply he.elim id
  intro h
  apply h.slide
  rw [coset,mul_inv_rev,mul_assoc,inv_mul_cancel_left,← map_inv,← map_mul]
  exact T.mem_home hu

end Parafree.Coherence.Twin.Stencil

end
