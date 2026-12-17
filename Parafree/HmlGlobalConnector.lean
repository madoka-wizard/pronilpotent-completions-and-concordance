module

public import Parafree.HmlCosetWeights
public import Parafree.HmlMovingSubgroup
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The only fixed coset of a nonidentity element of an associated factor
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

theorem j_injective (s : Bool) : Function.Injective (T.j s) :=
  (T.coord s).injective.comp T.P.A.subtype_injective

theorem j_complement (s : Bool) : Nonempty (Complement (T.J s)) := by
  cases s
  · rw [T.J_false];exact ⟨T.P.comp⟩
  rw [T.J_true];exact ⟨T.other⟩

theorem j_malnormal (s : Bool) {g x : T.P.B} (hx : x ∈ T.J s) (hne : x ≠ 1)
    (hh : g*x*g⁻¹ ∈ T.J s) : g ∈ T.J s := by
  obtain ⟨C⟩ := T.j_complement s
  have h : Generates (T.J s) ⊤ C.S :=
    ⟨le_top,fun _ _ => Subgroup.mem_top _,fun {J} h h' => (C.generate J h h').ge⟩
  refine factor_malnormal h ?_ (Subgroup.mem_top _) hx hne hh
  intro D _ f z hf
  obtain ⟨k,hk,hk'⟩ := C.extend D hf.hom (fun b => z b.val)
  exact ⟨k,fun a _ b _ => map_mul k a b,fun a ha => hk ⟨a,ha⟩,fun b hb => hk' ⟨b,hb⟩⟩

theorem fixed_edge (s r : Bool) {a : T.P.A} (ha : a ≠ 1)
    {q : T.P.B ⧸ T.J r} (hq : T.j s a • q = q) :
    s = r ∧ q = start (T.J r) := by
  have hh : T.j s a ∈ T.J s := ⟨a,rfl⟩
  have hn : T.j s a ≠ 1 := fun e => ha (T.j_injective s (e.trans (map_one _).symm))
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  have he : x⁻¹*T.j s a*(x⁻¹)⁻¹ ∈ T.J r := by
    rw [inv_inv,mul_assoc]
    exact QuotientGroup.eq.mp hq.symm
  have hsr : s = r := by
    by_contra h
    have hu : r = !s := by cases s <;> cases r <;> simp_all
    rw [hu] at he
    exact hn (T.separated s _ _ hh he)
  subst r
  have hx := T.j_malnormal s hh hn he
  refine ⟨rfl,QuotientGroup.eq.mpr ?_⟩
  rwa [mul_one]

def edgeWeight (s : Bool) : Labelled T.P.B (T.P.B ⧸ T.J s) T.P.A :=
  (T.coset_weights (T.J s) ((Group.fg_iff_subgroup_fg _).mp (T.j_fg s))).choose.post
    (MonoidHom.ofInjective (T.j_injective s)).symm.toMonoidHom

theorem edge_action (s : Bool) (x : T.P.B) (q : T.P.B ⧸ T.J s) :
    (T.edgeWeight s).act x q = x • q :=
  (T.coset_weights (T.J s) ((Group.fg_iff_subgroup_fg _).mp (T.j_fg s))).choose_spec.1 x q

theorem edge_at_root (s : Bool) (a : T.P.A) :
    (T.edgeWeight s).val (T.j s a) (start (T.J s)) = a := by
  let e := MonoidHom.ofInjective (T.j_injective s)
  let R := (T.coset_weights (T.J s) ((Group.fg_iff_subgroup_fg _).mp (T.j_fg s))).choose
  have he : R.val (e a).val (start (T.J s)) = e a :=
    (T.coset_weights (T.J s) ((Group.fg_iff_subgroup_fg _).mp (T.j_fg s))).choose_spec.2 (e a)
  change e.symm (R.val (e a).val (start (T.J s))) = a
  rw [he,e.symm_apply_apply]

end Parafree.Coherence.Twin

end

/-!
## Combining disjoint labelled sets over a finite index type
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

def Labelled.sigma {I : Type} [Finite I] {F : I → Type u} (R : ∀ i, Labelled B (F i) L) :
    Labelled B (Σ i, F i) L where
  act :=
    { toFun := fun b => Equiv.sigmaCongrRight fun i => (R i).act b
      map_one' := by
        apply Equiv.ext
        rintro ⟨i,x⟩
        change Sigma.mk i ((R i).act 1 x) = Sigma.mk i x
        rw [map_one];rfl
      map_mul' := by
        intro a b
        apply Equiv.ext
        rintro ⟨i,x⟩
        change Sigma.mk i ((R i).act (a*b) x) =
          Sigma.mk i ((R i).act a ((R i).act b x))
        rw [map_mul];rfl }
  val b x := (R x.1).val b x.2
  mul a b x := (R x.1).mul a b x.2
  finite b := by
    refine (Set.finite_iUnion (fun i => ((R i).finite b).image (Sigma.mk i))).subset ?_
    rintro ⟨i,x⟩ h
    exact Set.mem_iUnion.mpr ⟨i,x,h,rfl⟩

namespace Labelled

variable (R : Labelled A X L)

def Off (o : X) := {x : X | ¬ ∃ a : A, R.act a o = x}

theorem off_move (o : X) (b : A) (x : X) (h : x ∈ R.Off o) :
    R.act b x ∈ R.Off o := by
  rintro ⟨a,ha⟩
  apply h
  exact ⟨b⁻¹*a,by rw [map_mul,Equiv.Perm.mul_apply,ha,← Equiv.Perm.mul_apply,
    ← map_mul,inv_mul_cancel,map_one];rfl⟩

def outside (o : X) : Labelled A (R.Off o) L := R.part _ (R.off_move o)

theorem outside_val (o : X) (a : A) (x : R.Off o) :
    (R.outside o).val a x = R.val a x.val := rfl

theorem outside_act (o : X) (a : A) (x : R.Off o) :
    ((R.outside o).act a x).val = R.act a x.val := rfl

end Labelled

end Parafree.Coherence.Metric

end

/-!
## Base and neighbouring coset actions for the HNN relation
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

structure Connector (T : Twin G) (X L : Type u) [Group L] where
  R : Labelled T.P.B X L
  o : X
  k : Bool → L
  flip : ∀ s, k (!s) = (k s)⁻¹
  matchRoot : ∀ (s : Bool) a, R.act (T.j s a) o = o →
    R.act (T.j (!s) a) o = o ∧
      R.val (T.j (!s) a) o * k s = k s * R.val (T.j s a) o

variable {X L : Type u} [Group L] {T : Twin G}

namespace Connector

variable (C : Connector T X L)

def side (s : Bool) := C.R.pull (T.j s)
abbrev Far (s : Bool) := (C.side s).Off C.o
abbrev Wing (s : Bool) := (T.P.B ⧸ T.J (!s)) × ↥(C.Far s)
abbrev Space := X ⊕ (Σ s, C.Wing s) ⊕ (ℕ × T.P.B)

def wingAct (s : Bool) := (T.edgeWeight (!s)).induce ((C.side s).outside C.o)

def total : Labelled T.P.B C.Space L :=
  C.R.sum ((Labelled.sigma C.wingAct).sum (Labelled.regular _ _))

def edge (s : Bool) := C.total.pull (T.j s)

def center (x : X) : C.Space := Sum.inl x

def aux (s : Bool) (q : T.P.B ⧸ T.J (!s)) (x : C.Far s) : C.Space :=
  .inr (.inl ⟨s,q,x⟩)

def port (s : Bool) (x : C.Far s) := C.aux s (start _) x

def extra (i : ℕ) (b : T.P.B) : C.Space := .inr (.inr (i,b))

theorem center_act (s : Bool) (a : T.P.A) (x : X) :
    (C.edge s).act a (C.center x) = C.center ((C.side s).act a x) := rfl
theorem center_val (s : Bool) (a : T.P.A) (x : X) :
    (C.edge s).val a (C.center x) = (C.side s).val a x := rfl

theorem aux_act (r s : Bool) (q : T.P.B ⧸ T.J (!s)) (x : C.Far s) (a : T.P.A) :
    (C.edge r).act a (C.aux s q x) =
      C.aux s (T.j r a • q) (((C.side s).outside C.o).act
        ((T.edgeWeight (!s)).val (T.j r a) q) x) := by
  rw [← T.edge_action]
  rfl

theorem port_act (s : Bool) (x : C.Far s) (a : T.P.A) :
    (C.edge (!s)).act a (C.port s x) =
      C.port s (((C.side s).outside C.o).act a x) := by
  unfold port
  rw [C.aux_act,T.edge_at_root,show T.j (!s) a • start (T.J (!s)) = start (T.J (!s))
    from Fractions.start_fixed (T.J (!s)) ⟨T.j (!s) a,⟨a,rfl⟩⟩]

theorem port_val (s : Bool) (x : C.Far s) (a : T.P.A) :
    (C.edge (!s)).val a (C.port s x) = (C.side s).val a x.val := by
  change (C.side s).val ((T.edgeWeight (!s)).val (T.j (!s) a) (start _)) x.val = _
  rw [T.edge_at_root]

theorem port_injective (s : Bool) : Function.Injective (C.port s) := by
  intro x y he
  simpa only [port,aux,Sum.inr.injEq,Sum.inl.injEq,Sigma.mk.injEq,heq_eq_eq,
    Prod.mk.injEq,true_and] using he

theorem extra_act (s : Bool) (i : ℕ) (b : T.P.B) (a : T.P.A) :
    (C.edge s).act a (C.extra i b) = C.extra i (T.j s a * b) := rfl

end Connector

end Parafree.Coherence.Twin

end

/-!
## Compatibility of the partial gluing at the distinguished orbit
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

variable {X L : Type u} [Group L] {T : Twin G}

namespace Connector

variable (C : Connector T X L)

def rootCost (s : Bool) (a : T.P.A) :=
  (C.side (!s)).val a C.o * C.k s * ((C.side s).val a C.o)⁻¹

theorem cost_one (s : Bool) : C.rootCost s 1 = C.k s := by simp [rootCost,Labelled.one]

theorem cost_inv (s : Bool) (a : T.P.A) :
    C.rootCost (!s) a = (C.rootCost s a)⁻¹ := by
  simp only [rootCost,C.flip s,Bool.not_not,mul_inv_rev,inv_inv,mul_assoc]

theorem cost_mul (s : Bool) (a b : T.P.A) :
    C.rootCost s (a*b) =
      (C.side (!s)).val a ((C.side (!s)).act b C.o) * C.rootCost s b *
        ((C.side s).val a ((C.side s).act b C.o))⁻¹ := by
  simp only [rootCost,Labelled.mul,mul_inv_rev,mul_assoc]

theorem paired_root (s : Bool) (a b : T.P.A)
    (h : (C.side s).act a C.o = (C.side s).act b C.o) :
    (C.side (!s)).act a C.o = (C.side (!s)).act b C.o ∧ C.rootCost s a = C.rootCost s b := by
  let c := b⁻¹*a
  have hc : (C.side s).act c C.o = C.o := by
    rw [show c = b⁻¹*a from rfl,map_mul,Equiv.Perm.mul_apply,h,← Equiv.Perm.mul_apply,
      ← map_mul,inv_mul_cancel,map_one];rfl
  have hh : (C.side (!s)).act c C.o = C.o ∧
      (C.side (!s)).val c C.o * C.k s = C.k s * (C.side s).val c C.o := C.matchRoot s c hc
  have hk : C.rootCost s c = C.k s := by rw [rootCost,hh.2,mul_inv_cancel_right]
  have he : a = b*c := (mul_inv_cancel_left b a).symm
  rw [he,map_mul,Equiv.Perm.mul_apply,hh.1,C.cost_mul,hk,hc,hh.1]
  exact ⟨rfl,rfl⟩

def Join (s : Bool) (x y : C.Space) (l : L) : Prop :=
  (∃ a : T.P.A, x = C.center ((C.side s).act a C.o) ∧
    y = C.center ((C.side (!s)).act a C.o) ∧ l = C.rootCost s a) ∨
  (∃ q : C.Far s, x = C.center q.val ∧ y = C.port s q ∧ l = 1) ∨
  (∃ q : C.Far (!s), x = C.port (!s) q ∧ y = C.center q.val ∧ l = 1)

variable {C} {s : Bool} {x y z : C.Space} {k l : L}

theorem Join.reverse (h : C.Join s x y l) : C.Join (!s) y x l⁻¹ := by
  rcases h with ⟨a,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩
  · exact Or.inl ⟨a,rfl,by rw [Bool.not_not],(C.cost_inv s a).symm⟩
  · cases s <;> exact Or.inr (Or.inr ⟨q,rfl,rfl,inv_one⟩)
  exact Or.inr (Or.inl ⟨q,rfl,rfl,inv_one⟩)

theorem Join.unique (h : C.Join s x y k) (h' : C.Join s x z l) :
    y = z ∧ k = l := by
  rcases h with ⟨a,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩
  · rcases h' with ⟨b,e,rfl,rfl⟩|⟨r,e,_⟩|⟨r,e,_⟩
    · obtain ⟨he,hk⟩ := C.paired_root s a b (Sum.inl.inj e)
      rw [he,hk];exact ⟨rfl,rfl⟩
    · exact (r.property ⟨a,Sum.inl.inj e⟩).elim
    cases e
  · rcases h' with ⟨b,e,_⟩|⟨r,e,rfl,rfl⟩|⟨r,e,_⟩
    · exact (q.property ⟨b,(Sum.inl.inj e).symm⟩).elim
    · rw [show q = r from Subtype.ext (Sum.inl.inj e)]
      exact ⟨rfl,rfl⟩
    cases e
  rcases h' with ⟨b,e,_⟩|⟨r,e,_⟩|⟨r,e,rfl,rfl⟩
  · cases e
  · cases e
  rw [C.port_injective _ e]
  exact ⟨rfl,rfl⟩

end Connector

end Parafree.Coherence.Twin

end

/-!
## The unpaired orbits are free and countably infinite in number
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

variable {X L : Type u} [Group L] {T : Twin G}

namespace Connector

variable (C : Connector T X L)

theorem join_move {s : Bool} {x y : C.Space} {l : L} (h : C.Join s x y l) (a : T.P.A) :
    C.Join s ((C.edge s).act a x) ((C.edge (!s)).act a y)
      ((C.edge (!s)).val a y * l * ((C.edge s).val a x)⁻¹) := by
  rcases h with ⟨b,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩
  · exact Or.inl ⟨a*b,by rw [C.center_act,map_mul];rfl,
      by rw [C.center_act,map_mul];rfl,(C.cost_mul s a b).symm⟩
  · exact Or.inr (Or.inl ⟨((C.side s).outside C.o).act a q,rfl,C.port_act _ _ _,
      by rw [C.port_val,C.center_val,mul_one,mul_inv_cancel]⟩)
  have he := C.port_act (!s) q a
  have hh := C.port_val (!s) q a
  rw [Bool.not_not] at he hh
  exact Or.inr (Or.inr ⟨((C.side (!s)).outside C.o).act a q,he,rfl,
    by rw [hh,C.center_val,mul_one,mul_inv_cancel]⟩)

def links : Pairing C.edge where
  rel := C.Join
  reverse := Join.reverse
  unique := Join.unique
  move := C.join_move

theorem at_center (s : Bool) (x : X) : ¬ C.links.Spare s (C.center x) := by
  intro h
  by_cases hx : x ∈ C.Far s
  · exact h ⟨_,_,Or.inr (Or.inl ⟨⟨x,hx⟩,rfl,rfl,rfl⟩)⟩
  have he : ∃ a : T.P.A, (C.side s).act a C.o = x := Classical.byContradiction hx
  obtain ⟨a,rfl⟩ := he
  exact h ⟨_,_,Or.inl ⟨a,rfl,rfl,rfl⟩⟩

theorem at_port (s : Bool) (q : C.Far s) : ¬ C.links.Spare (!s) (C.port s q) := by
  intro h
  cases s <;> exact h ⟨_,_,Or.inr (Or.inr ⟨q,rfl,rfl,rfl⟩)⟩

theorem free : C.links.Free := by
  rintro s (x|⟨r,q,y⟩|⟨n,b⟩) hx a he
  · exact (C.at_center s x hx).elim
  · by_contra hn
    change (C.edge s).act a (C.aux r q y) = C.aux r q y at he
    rw [C.aux_act] at he
    simp only [aux,Sum.inr.injEq,Sum.inl.injEq,Sigma.mk.injEq,heq_eq_eq,
      Prod.mk.injEq,true_and] at he
    obtain ⟨hs,hq⟩ := T.fixed_edge s (!r) hn he.1
    subst s q
    exact C.at_port r y hx
  change (C.edge s).act a (C.extra n b) = C.extra n b at he
  rw [C.extra_act] at he
  have hh : T.j s a * b = b := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he))
  exact T.j_injective s (by rw [map_one];exact mul_right_cancel (hh.trans (one_mul _).symm))

theorem extra_free (s : Bool) (i : ℕ) : C.links.Spare s (C.extra i 1) := by
  rintro ⟨x,k,h⟩
  change C.Join s _ _ _ at h
  rcases h with ⟨_,hh,_⟩|⟨_,hh,_⟩|⟨_,hh,_⟩ <;> cases hh

theorem many (s : Bool) : Infinite (C.links.Orbits s) := by
  apply C.links.plentiful (fun i => C.extra i 1) (C.extra_free s)
  intro i j a he
  rw [C.extra_act] at he
  exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he))

theorem anchor : C.links.Anchored := by
  refine ⟨{1,C.k false},by simp,?_⟩
  rintro x y k h
  change C.Join false x y k at h
  rcases h with ⟨a,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩
  · refine ⟨a⁻¹,?_⟩
    exact Or.inr (show _ = C.k false from (C.cost_mul false a⁻¹ a).symm.trans
      (by rw [inv_mul_cancel,C.cost_one]))
  · exact ⟨1,by simp [Labelled.one]⟩
  exact ⟨1,by simp [Labelled.one]⟩

end Connector

end Parafree.Coherence.Twin

end

/-!
## Permutations with finite displacement in the group coordinate
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

/-- Finiteness of each set of increments is independent of every
choice of finite generators. -/
def RetractsOnto (H : Subgroup B) : Prop :=
  ∃ r : B → B, (∀ x, r x ∈ H) ∧ (∀ x ∈ H, r x = x) ∧
    ∀ a, (Set.range fun x => (r x)⁻¹ * r (x*a)).Finite

theorem retract_top (B : Type u) [Group B] : RetractsOnto (⊤ : Subgroup B) := by
  refine ⟨id,Subgroup.mem_top,fun _ _ => rfl,fun a => (Set.finite_singleton a).subset ?_⟩
  rintro _ ⟨x,rfl⟩
  exact inv_mul_cancel_left x a

theorem RetractsOnto.trivial {H : Subgroup B} (h : H = ⊥) : RetractsOnto H := by
  subst H
  exact ⟨fun _ => 1,fun _ => Subgroup.one_mem _,fun _ hx => (Subgroup.mem_bot.mp hx).symm,
    fun _ => Set.finite_range_const⟩

def stepValue (e : Equiv.Perm (X × L)) (p : X × L) := (e p).2 * p.2⁻¹

def limited (X L : Type u) [Group L] : Subgroup (Equiv.Perm (X × L)) where
  carrier := {e | (Set.range (stepValue e)).Finite}
  one_mem' := by
    refine (Set.finite_singleton (1 : L)).subset ?_
    rintro _ ⟨p,rfl⟩
    exact mul_inv_cancel _
  mul_mem' := by
    intro a b ha hb
    change (Set.range (stepValue a)).Finite at ha
    change (Set.range (stepValue b)).Finite at hb
    apply ((ha.prod hb).image (fun x => x.1*x.2)).subset
    rintro _ ⟨p,rfl⟩
    refine ⟨(stepValue a (b p),stepValue b p),⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,?_⟩
    simp only [stepValue,Equiv.Perm.mul_apply,mul_assoc,inv_mul_cancel_left]
  inv_mem' := by
    intro a ha
    change (Set.range (stepValue a)).Finite at ha
    apply (ha.image Inv.inv).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨a⁻¹ p,rfl⟩,by simp [stepValue]⟩

theorem lift_limited {e : Equiv.Perm X} {v : X → L} (hv : (Set.range v).Finite) :
    liftPerm e v ∈ limited X L := by
  apply hv.subset
  rintro _ ⟨⟨x,b⟩,rfl⟩
  exact ⟨x,(mul_inv_cancel_right _ _).symm⟩

theorem Labelled.limited_move (R : Labelled B X L) (b : B) : R.move b ∈ limited X L :=
  lift_limited (R.range_finite b)

theorem retract_by_action {H : Subgroup B} (ρ : B →* Equiv.Perm (X × H))
    (hl : ∀ b, ρ b ∈ limited X H) (o : X) (h : ∀ x : H, ρ x.val (o,1) = (o,x)) :
    RetractsOnto H := by
  let r (g : B) := (ρ g⁻¹ (o,1)).2⁻¹
  refine ⟨fun g => (r g).val,fun x => (r x).property,?_,?_⟩
  · intro x hx
    have hh := h (⟨x,hx⟩ : H)⁻¹
    change ρ x⁻¹ _ = _ at hh
    simp only [r,hh,inv_inv]
  intro a
  have ha : (Set.range (stepValue (ρ a⁻¹))).Finite := hl _
  apply (ha.image (fun z : H => z.val⁻¹)).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨_,⟨ρ x⁻¹ (o,1),rfl⟩,?_⟩
  simp only [stepValue,r,mul_inv_rev,Subgroup.coe_mul,Subgroup.coe_inv,inv_inv,
    map_mul,Equiv.Perm.mul_apply]

end Parafree.Coherence.Metric

end

/-!
## A global labelled action with the prescribed stable value
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

variable {X L : Type u} [Group L] {T : Twin G}

namespace Connector

variable (C : Connector T X L)

theorem action [Countable X] :
    ∃ ρ : G →* Equiv.Perm (C.Space × L), (∀ g, ρ g ∈ limited C.Space L) ∧
      (∀ b x y, ρ (T.P.i b) (C.center x,y) = (C.center (C.R.act b x),C.R.val b x*y)) ∧
      ∀ y, ρ T.P.t (C.center C.o,y) = (C.center C.o,C.k false * y) := by
  let _ := countable_fg T.P.B
  let _ : ∀ s, Countable (T.P.B ⧸ T.J s) := fun s =>
    (show Function.Surjective (fun b : T.P.B => (QuotientGroup.mk b : T.P.B ⧸ T.J s))
      from QuotientGroup.mk_surjective).countable
  let _ : Countable C.Space := by unfold Space Wing;infer_instance
  let _ := (Group.fg_iff_subgroup_fg _).mpr T.P.fgA
  obtain ⟨p,v,hv,hp,he⟩ := C.links.realization C.free C.anchor C.many
  let g := liftPerm p v
  have hh (a : T.P.A) : C.total.move (T.P.β a) = g * C.total.move a.val * g⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [← T.j_true,← T.j_false]
    exact he a
  obtain ⟨ρ,ht,hb⟩ := T.P.univ _ C.total.move g hh
  have ha : (limited C.Space L).comap ρ = ⊤ := by
    apply T.P.gen
    · change ρ T.P.t ∈ limited _ _
      rw [ht]
      exact lift_limited hv
    intro b
    change ρ (T.P.i b) ∈ limited _ _
    rw [hb]
    exact C.total.limited_move _
  refine ⟨ρ,fun a => show a ∈ (limited C.Space L).comap ρ from ha.symm ▸
    Subgroup.mem_top a,?_,?_⟩
  · intro b x y
    rw [hb]
    rfl
  have hr : C.Join false (C.center C.o) (C.center C.o) (C.k false) :=
    Or.inl ⟨1,by rw [map_one];rfl,by rw [map_one];rfl,(C.cost_one false).symm⟩
  obtain ⟨ho,hk⟩ := hp _ _ _ hr
  intro y
  rw [ht]
  change (p _,v _ * y) = _
  rw [ho,hk]

end Connector

end Parafree.Coherence.Twin

end
