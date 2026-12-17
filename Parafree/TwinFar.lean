module

public import Parafree.TwinTrace
import Lean.Elab.Tactic.Omega

/-!
# One and two turns in free-factor neighbourhoods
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

variable {D E : Set T.P.B} {u₁ u₂ : T.P.A} {L : Set T.P.A}


def Tube (D : Set T.P.B) (s : Bool) (x : T.P.B) : Prop :=
  ∃ a ∈ T.J s, ∃ d ∈ D, a*d = x

def Bend (D : Set T.P.B) (s : Bool) (x y : T.P.B) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ T.J s, x*(a⁻¹*c*b) = y

def Twice (D : Set T.P.B) (s : Bool) (x y : T.P.B) : Prop :=
  ∃ z, T.Bend D s x z ∧ T.Bend D s y z

def shortSet (D : Set T.P.B) : Set T.P.A :=
  {u | ∃ s, T.Twice D (!s) 1 (T.j s u)}

theorem bend_self (h : 1 ∈ D) (s : Bool) (x : T.P.B) : T.Bend D s x x :=
  ⟨1,h,1,h,1,Subgroup.one_mem _,by simp⟩

variable {T}

theorem Bend.sym (h : T.Bend D s a b) : T.Bend D s b a := by
  obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := h
  exact ⟨v,hv,u,hu,w⁻¹,(T.J s).inv_mem hw,by
    simp only [mul_assoc,mul_inv_cancel_left,mul_one,inv_mul_cancel]⟩

theorem Bend.move (h : T.Bend D s a b) (x : T.P.B) : T.Bend D s (x*a) (x*b) := by
  obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := h
  exact ⟨u,hu,v,hv,w,hw,mul_assoc _ _ _⟩

theorem Bend.mono (h : T.Bend D s a b) (he : D ⊆ E) : T.Bend E s a b := by
  obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := h
  exact ⟨u,he hu,v,he hv,w,hw,rfl⟩

theorem Twice.sym (h : T.Twice D s a b) : T.Twice D s b a := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨x,hy,hx⟩

theorem Twice.move (h : T.Twice D s a b) (x : T.P.B) : T.Twice D s (x*a) (x*b) := by
  obtain ⟨y,hx,hy⟩ := h
  exact ⟨x*y,hx.move x,hy.move x⟩

theorem short_inv (h : u₁ ∈ T.shortSet D) : u₁⁻¹ ∈ T.shortSet D := by
  obtain ⟨s,h⟩ := h
  have he := h.sym.move (T.j s u₁)⁻¹
  rw [inv_mul_cancel,mul_one] at he
  exact ⟨s,by rw [map_inv];exact he⟩

theorem short_diff (h : T.Twice D (!s) (T.j s u₁) (T.j s u₂)) :
    u₁⁻¹*u₂ ∈ T.shortSet D := by
  have he := h.move (T.j s u₁)⁻¹
  rw [inv_mul_cancel] at he
  exact ⟨s,by rw [map_mul,map_inv];exact he⟩

end Parafree.Coherence.Twin

end

/-!
## Pulling a turn back from a fine finite quotient
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}

variable {D E : Set T.P.B} {u₁ u₂ : T.P.A} {L : Set T.P.A}


structure Recall (K F : Stage G) (D : Set T.P.B) (g : T.P.B) : Prop where
  one : ∀ b ∈ D, ∀ s, ∀ a ∈ T.J s, T.base F (g*b⁻¹) = T.base F a → g*b⁻¹ ∈ T.J s
  two : ∀ a ∈ D, ∀ b ∈ D, ∀ s, T.Accurate K F s (!s) a⁻¹ (g*b⁻¹)

theorem recall (K : Stage G) (hd : D.Finite) (g : T.P.B) :
    Eventually (fun F => T.Recall K F D g) := by
  have ha : Eventually (fun F => ∀ b ∈ D, ∀ s, ∀ a ∈ T.J s,
      T.base F (g*b⁻¹) = T.base F a → g*b⁻¹ ∈ T.J s) :=
    Eventually.all_set hd fun b _ => Eventually.all fun s => T.test_j s (g*b⁻¹)
  have hb : Eventually (fun F => ∀ a ∈ D, ∀ b ∈ D, ∀ s,
      T.Accurate K F s (!s) a⁻¹ (g*b⁻¹)) :=
    Eventually.all_set hd fun a _ => Eventually.all_set hd fun b _ =>
      Eventually.all fun s => T.accurate K s (!s) a⁻¹ (g*b⁻¹)
  exact (ha.both hb).mono fun _ h => ⟨h.1,h.2⟩

variable {T}

theorem Recall.tube (h : T.Recall K F D g) (ht : T.zone F D s x (x*T.base F g)) :
    T.Tube D s g := by
  obtain ⟨a,ha,b,hb,e⟩ := ht
  have he : T.base F (g*b⁻¹) = T.base F a := by
    rw [map_mul,← mul_left_cancel e,← map_mul,mul_inv_cancel_right]
  exact ⟨_,h.one b hb s a ha he,b,hb,inv_mul_cancel_right _ _⟩

theorem Recall.bend (h : T.Recall K F D g)
    (ht : T.joint F D (!s) (x*T.base F (T.j s u₁)) (x*T.base F g)) :
    ∃ a : T.P.A, T.base K (T.j s u₁) = T.base K (T.j s a) ∧
      T.Bend D (!s) (T.j s a) g := by
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := ht.expansion
  rw [mul_assoc,← map_mul] at e
  have he : T.base F (g*b⁻¹) = T.base F (T.j s u₁*a⁻¹*c) := by
    rw [map_mul,← mul_left_cancel e,← map_mul,mul_assoc (T.j s u₁),
      mul_inv_cancel_right,← mul_assoc]
  obtain ⟨_,⟨u,rfl⟩,d,hd,hg,hu⟩ := h.two a ha b hb s _ ⟨u₁,rfl⟩ _ hc he
  refine ⟨u,hu,a,ha,b,hb,d,hd,?_⟩
  rw [← mul_assoc,← mul_assoc,← hg,inv_mul_cancel_right]

end Parafree.Coherence.Twin

end

/-!
## A graph with corrections controlled on a prescribed finite set
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}

variable {D E : Set T.P.B} {u₁ u₂ : T.P.A} {L : Set T.P.A}


def stencil (K F : Stage G) (D : Set T.P.B) (hh : T.Clear F) (hr : F.Refines K)
    (hd : 1 ∈ D) (hc : T.Recall K F D 1) : T.Stencil K F where
  clear := hh
  refines := hr
  D := D
  one := hd
  L := T.shortSet D
  sym := fun _ h => short_inv h
  small := by
    intro s x a h
    obtain ⟨b,hb,he⟩ := hc.bend (x := x) (s := s) (u₁ := a)
      (by rw [map_one,mul_one];exact h.sym)
    exact ⟨b,⟨s,1,T.bend_self hd _ _,he⟩,hb⟩

def expand (D : Set T.P.B) := D ∪ {x | ∃ s, ∃ a ∈ T.shortSet D, T.j s a = x}

theorem finite_expansion (hd : D.Finite) (hl : (T.shortSet D).Finite) :
    (T.expand D).Finite := by
  apply hd.union
  apply (Set.finite_iUnion (fun s => hl.image (T.j s))).subset
  rintro _ ⟨s,a,ha,rfl⟩
  exact Set.mem_iUnion.mpr ⟨s,a,ha,rfl⟩

theorem choose_stencil (K : Stage G) (hd : D.Finite) (h₁ : 1 ∈ D) (he : E.Finite) :
    ∃ (F : Stage G) (P : T.Stencil K F), P.D = D ∧ P.L = T.shortSet D ∧
      ∀ g ∈ E, T.Recall K F D g := by
  have hc : Eventually (fun F => ∀ g ∈ E, T.Recall K F D g) :=
    Eventually.all_set he fun g _ => T.recall K hd g
  obtain ⟨F,hF,hr,hc,h⟩ := T.get_clear
    ((Eventually.after K).both ((T.recall K hd 1).both hc))
  exact ⟨F,T.stencil K F D hF hr h₁ hc,rfl,rfl,h⟩

namespace Stencil

variable {T} {P : T.Stencil K F}

theorem width (hD : P.D = D) (hL : P.L = T.shortSet D) : P.wide = T.expand D := by
  rw [wide,hD,hL];rfl

end Stencil

end Parafree.Coherence.Twin

end

/-!
## The restricted common link of a horizontal label outside an attachment
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


theorem outside (hr : T.Recall K F P.D g) (ho : ¬T.Tube P.D s g)
    (x : F.Q) : ¬ T.zone F P.D s x (x*T.base F g) :=
  fun h => ho (hr.tube h)

theorem off_red (hr : T.Recall K F P.D g) (ho : ¬T.Tube P.D s g)
    (x : F.Q) (t : Bool) (i : T.P.X) :
    ¬P.graph.adj (T.red F x s) (T.ink F (x*T.base F g) t i) := by
  intro h
  have hh := P.ink_link (x := x) (y := x*T.base F g) ⟨g,rfl⟩ h
  exact P.outside hr ho x ((T.zone_self P.one _ _).slide hh.2)

theorem off_cloud (hr : T.Recall K F P.D g) (ho : ¬T.Tube P.D s g)
    (x : F.Q) (t : Bool) (i : T.P.X) :
    T.ink F (x*T.base F g) t i ∉ P.cloud x s := by
  rintro ⟨y,hy,k,he⟩
  have hx : T.same F (x*T.base F g) y :=
    (show T.same F x (x*T.base F g) from ⟨g,rfl⟩).sym.trans hy.same
  exact P.outside hr ho x (by rw [(P.clear.ink hx he).1];exact hy)

def commonLink (x : F.Q) (s : Bool) (g : T.P.B) (t : Bool) (i : T.P.X) :=
  P.graph.link (T.red F x s) ∩ P.graph.link (T.ink F (x*T.base F g) t i)

theorem attachment (hr : T.Recall K F P.D g) (ho : ¬T.Tube P.D s g)
    (hl : l ∈ P.commonLink x s g t i) :
    ∃ (u v : T.P.A) (k : T.I), l = T.ink F (x*T.base F (T.j s u)) s (.inl k) ∧
      T.base K (T.j s u) = T.base K (T.j s v) ∧ T.Bend P.D (!s) (T.j s v) g := by
  obtain ⟨a,k,rfl⟩ := P.links hl.1
  have hh := T.port_same.mp (T.port_j F x s a)
  have he := (T.same_of_coset hh).sym.trans
    (show T.same F x (x*T.base F g) from ⟨g,rfl⟩)
  have hm := P.off_link he (fun h => P.outside hr ho x (h.slide hh))
    (P.graph.sym hl.2)
  obtain ⟨v,hv,h⟩ := hr.bend hm
  exact ⟨a,v,k,rfl,hv,h⟩

theorem off_clique (hL : P.L = T.shortSet P.D) (hr : T.Recall K F P.D g)
    (ho : ¬T.Tube P.D s g) (x : F.Q) (t : Bool) (i : T.P.X) :
    P.graph.Clique (P.commonLink x s g t i) := by
  intro l hl m hm hn
  obtain ⟨a,b,k,rfl,ha,hb⟩ := P.attachment hr ho hl
  obtain ⟨c,d,j,rfl,hc,hd⟩ := P.attachment hr ho hm
  refine P.local_adj ?_ hn
  refine ⟨a⁻¹*c,?_,b⁻¹*d,hL.symm ▸ short_diff ⟨g,hb,hd⟩,?_⟩
  · rw [map_mul,map_inv,map_mul,map_inv,mul_assoc,mul_inv_cancel_left]
  simp only [map_mul,map_inv,ha,hc]

end Parafree.Coherence.Twin.Stencil

end

/-!
## Lifting two consecutive turns of bounded total displacement
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}

variable {D E : Set T.P.B} {u₁ u₂ : T.P.A} {L : Set T.P.A}


theorem straighten (a b p q r t u v : T.P.B) :
    a*(p⁻¹*u*q) = b*(r⁻¹*v*t) ↔ p*(a⁻¹*b)*r⁻¹ = u*(q*t⁻¹)*v⁻¹ := by
  constructor
  · intro h
    simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,mul_inv_cancel,mul_one] using
      congrArg (fun z => p*(a⁻¹*z)*(t⁻¹*v⁻¹)) h.symm
  intro h
  simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,inv_mul_cancel,mul_one] using
    congrArg (fun z => a*p⁻¹*z*(v*t)) h.symm

def Exact (K : Stage G) (D : Set T.P.B) (s : Bool) (x : T.P.B) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ∀ r ∈ D, ∀ t ∈ D,
    ∀ z ∈ T.double s (T.J s) (q*t⁻¹),
      T.base K (p*x*r⁻¹) = T.base K z → p*x*r⁻¹ ∈ T.double s (T.J s) (q*t⁻¹)

theorem exact_at (hd : D.Finite) (s : Bool) (x : T.P.B) :
    Eventually (fun K => T.Exact K D s x) := by
  have hf := (Group.fg_iff_subgroup_fg _).mp (T.j_fg s)
  exact Eventually.all_set hd fun p _ => Eventually.all_set hd fun q _ =>
    Eventually.all_set hd fun r _ => Eventually.all_set hd fun t _ =>
      T.test_double s (T.J s) hf (q*t⁻¹) (p*x*r⁻¹)

variable {T}

theorem Exact.pull (he : T.Exact K D s (a⁻¹*b)) {z : K.Q}
    (ha : T.joint K D s (T.base K a) z) (hb : T.joint K D s (T.base K b) z) :
    T.Twice D s a b := by
  obtain ⟨p,hp,q,hq,u,hu,e⟩ := ha.expansion
  obtain ⟨r,hr,t,ht,v,hv,f⟩ := hb.expansion
  have hh : T.base K (p*(a⁻¹*b)*r⁻¹) = T.base K (u*(q*t⁻¹)*v⁻¹) := by
    have hg := congrArg (fun w => T.base K p * ((T.base K a)⁻¹*w) *
      ((T.base K t)⁻¹*(T.base K v)⁻¹)) (f.trans e.symm)
    simpa only [map_mul,map_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,
      mul_inv_cancel,mul_one] using hg
  have hg := he p hp q hq r hr t ht _ ⟨u,hu,v⁻¹,(T.J s).inv_mem hv,rfl⟩ hh
  obtain ⟨c,hc,d,hd,he⟩ := hg
  refine ⟨_,⟨p,hp,q,hq,c,hc,rfl⟩,r,hr,t,ht,d⁻¹,(T.J s).inv_mem hd,?_⟩
  symm
  rw [T.straighten,inv_inv]
  exact he.symm

theorem Exact.single (he : T.Exact K D s (a⁻¹*b)) (h : 1 ∈ D)
    (hx : T.joint K D s (T.base K a) (T.base K b)) : T.Twice D s a b :=
  he.pull hx ((T.zone_self h s _).joint h)

end Parafree.Coherence.Twin

end

/-!
## No false common adjacency on a fixed bounded set
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}

variable {D E : Set T.P.B} {u₁ u₂ : T.P.A} {L : Set T.P.A}


variable {T}

theorem Exact.bend (he : T.Exact K D s (a⁻¹*b)) (h : 1 ∈ D)
    (hx : T.joint K D s (T.base K a) (T.base K b)) : T.Bend D s a b := by
  obtain ⟨p,hp,r,hr,u,hu,e⟩ := hx.expansion
  have hh : T.base K (p*(a⁻¹*b)*r⁻¹) = T.base K u := by
    rw [map_mul,map_mul,map_mul,map_inv,← e,inv_mul_cancel_left,← map_mul,
      ← map_mul]
    simp only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left]
  have hg := he p hp 1 h r hr 1 h u ⟨u,hu,1,Subgroup.one_mem _,by simp⟩ hh
  obtain ⟨c,hc,d,hd,he⟩ := hg
  have hm : p*(a⁻¹*b)*r⁻¹ ∈ T.J s :=
    he ▸ (T.J s).mul_mem ((T.J s).mul_mem hc (by simp)) hd
  refine ⟨p,hp,r,hr,_,hm,?_⟩
  simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left,mul_inv_cancel_left]

namespace Stencil

variable (P : T.Stencil K F) {i j : T.P.X}

theorem far (he : T.Exact K P.wide (!s) (a⁻¹*b)) (hn : ¬T.Twice P.wide (!s) a b) :
    P.Far s a b := fun _ h k => hn (he.pull h k)

theorem apart (x : F.Q) (he : ∀ u, T.Exact K P.wide u (a⁻¹*b))
    (ha : ¬T.Bend P.wide (!s) a b) (hb : ¬T.Bend P.wide (!t) b a) :
    ¬P.graph.adj (T.ink F (x*T.base F a) s i) (T.ink F (x*T.base F b) t j) := by
  intro h
  rcases P.spread_either x h with h|h
  · exact ha ((he _).bend P.one_wide h)
  exact hb ((he _).bend P.one_wide h).sym

end Stencil

end Parafree.Coherence.Twin

end
