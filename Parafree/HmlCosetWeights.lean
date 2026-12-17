module

public import Parafree.HmlEdgeIntersection
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Group actions with finitely supported changes in the fibre
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

def liftPerm (e : Equiv.Perm X) (f : X → L) : Equiv.Perm (X × L) where
  toFun p := (e p.1,f p.1 * p.2)
  invFun p := (e.symm p.1,(f (e.symm p.1))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem lift_apply (e : Equiv.Perm X) (f : X → L) (x : X) (y : L) :
    liftPerm e f (x,y) = (e x,f x*y) := rfl

structure Labelled (B X L : Type u) [Group B] [Group L] where
  act : B →* Equiv.Perm X
  val : B → X → L
  mul : ∀ a b x, val (a*b) x = val a (act b x) * val b x
  finite : ∀ a, {x | val a x ≠ 1}.Finite

namespace Labelled

variable (R : Labelled B X L)

theorem one (x : X) : R.val 1 x = 1 := by
  have hh := R.mul 1 1 x
  rw [one_mul,map_one,Equiv.Perm.one_apply] at hh
  exact (mul_left_cancel (hh.symm.trans (mul_one _).symm))

theorem inv (b : B) (x : X) : R.val b⁻¹ (R.act b x) = (R.val b x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← R.mul,inv_mul_cancel,R.one]

def move : B →* Equiv.Perm (X × L) where
  toFun b := liftPerm (R.act b) (R.val b)
  map_one' := by
    apply Equiv.ext
    rintro ⟨x,y⟩
    rw [lift_apply,R.one,map_one,one_mul];rfl
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨x,y⟩
    rw [Equiv.Perm.mul_apply,lift_apply,lift_apply,lift_apply,map_mul,R.mul,mul_assoc]
    rfl

theorem move_at (b : B) (x : X) (y : L) : R.move b (x,y) = (R.act b x,R.val b x*y) :=
  rfl

def pull (f : A →* B) : Labelled A X L where
  act := R.act.comp f
  val a := R.val (f a)
  mul a b x := by rw [map_mul,R.mul];rfl
  finite a := R.finite _

def post (f : L →* A) : Labelled B X A where
  act := R.act
  val b x := f (R.val b x)
  mul a b x := by rw [R.mul,map_mul]
  finite a := (R.finite a).subset fun x hx h => hx (by rw [h,map_one])

def sum (S : Labelled B Y L) : Labelled B (X ⊕ Y) L where
  act :=
    { toFun := fun b => Equiv.sumCongr (R.act b) (S.act b)
      map_one' := by
        apply Equiv.ext
        rintro (x|y) <;> simp
      map_mul' a b := by
        apply Equiv.ext
        rintro (x|y) <;> simp }
  val b := Sum.elim (R.val b) (S.val b)
  mul a b x := by cases x with
    | inl x => exact R.mul _ _ _
    | inr y => exact S.mul _ _ _
  finite b := by
    refine (((R.finite b).image Sum.inl).union ((S.finite b).image Sum.inr)).subset ?_
    rintro (x|y) h
    · exact Or.inl ⟨x,h,rfl⟩
    exact Or.inr ⟨y,h,rfl⟩

theorem range_finite (b : B) : (Set.range (R.val b)).Finite := by
  apply (((R.finite b).image (R.val b)).insert 1).subset
  rintro _ ⟨x,rfl⟩
  by_cases h : R.val b x = 1
  · exact Or.inl h
  exact Or.inr ⟨x,h,rfl⟩

end Labelled

end Parafree.Coherence.Metric

end

/-!
## An action on the cosets of each finitely generated subgroup of the free base
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

variable {T} {V : Subgroup T.P.B}

abbrev RegularBundle (V : Subgroup T.P.B) := ((T.P.B ⧸ V) → V) ⋊[translate V V] T.P.B

structure CosetSystem (V : Subgroup T.P.B) where
  act : T.P.B →* RegularBundle (T := T) V
  over : ∀ b, (act b).right = b

namespace CosetSystem

variable (R : CosetSystem (T := T) V)

def weight (b : T.P.B) (q : T.P.B ⧸ V) : V := (R.act b).left (b • q)

theorem weight_mul (a b : T.P.B) (q : T.P.B ⧸ V) :
    R.weight (a*b) q = R.weight a (b • q) * R.weight b q := by
  rw [weight,map_mul,SemidirectProduct.mul_left,R.over,mul_smul]
  change (R.act a).left _ * (R.act b).left (a⁻¹ • a • b • q) = _
  rw [inv_smul_smul]
  rfl

theorem weight_one (q : T.P.B ⧸ V) : R.weight 1 q = 1 := by rw [weight,map_one];rfl

theorem weight_inv (a : T.P.B) (q : T.P.B ⧸ V) :
    R.weight a⁻¹ q = (R.weight a (a⁻¹ • q))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← R.weight_mul,mul_inv_cancel,R.weight_one]

def finiteChanges : Subgroup T.P.B where
  carrier := {b | {q | R.weight b q ≠ 1}.Finite}
  one_mem' := by simp [weight_one]
  mul_mem' := by
    intro a b ha hb
    let e := MulAction.toPerm (α := T.P.B) (β := T.P.B ⧸ V) b
    change {q | R.weight a q ≠ 1}.Finite at ha
    change {q | R.weight b q ≠ 1}.Finite at hb
    refine ((ha.preimage (Set.injOn_of_injective e.injective)).union hb).subset ?_
    intro q hq
    by_contra hn
    have hu : R.weight a (b • q) = 1 := Classical.byContradiction fun h => hn (Or.inl h)
    have hv : R.weight b q = 1 := Classical.byContradiction fun h => hn (Or.inr h)
    exact hq (by rw [weight_mul,hu,hv,one_mul])
  inv_mem' := by
    intro a ha
    let e := MulAction.toPerm (α := T.P.B) (β := T.P.B ⧸ V) a⁻¹
    change {q | R.weight a q ≠ 1}.Finite at ha
    refine (ha.preimage (Set.injOn_of_injective e.injective)).subset ?_
    intro q hq
    exact fun h => hq (by rw [weight_inv,show R.weight a (a⁻¹ • q) = 1 from h,inv_one])

def labelled (hf : ∀ b, b ∈ R.finiteChanges) : Labelled T.P.B (T.P.B ⧸ V) V where
  act := MulAction.toPermHom _ _
  val := R.weight
  mul := R.weight_mul
  finite := hf

theorem base_id {hf : ∀ b, b ∈ R.finiteChanges}
    {S : Set T.P.B} (hs : Subgroup.closure S = V)
    (he : ∀ b, ∀ hb : b ∈ S, (R.labelled hf).move b (start V,1) =
      (start V,⟨b,hs ▸ Subgroup.subset_closure hb⟩)) :
    ∀ x : V, R.weight x.val (start V) = x := by
  let L : Subgroup T.P.B :=
    { carrier := {b | b ∈ V ∧ (R.weight b (start V)).val = b}
      one_mem' := ⟨V.one_mem,by rw [weight_one];rfl⟩
      mul_mem' := by
        intro a b ha hb
        refine ⟨V.mul_mem ha.1 hb.1,?_⟩
        rw [weight_mul,show b • start V = start V from Fractions.start_fixed _ ⟨_,hb.1⟩,
          Subgroup.coe_mul,ha.2,hb.2]
      inv_mem' := by
        intro a ha
        refine ⟨V.inv_mem ha.1,?_⟩
        rw [weight_inv,show a⁻¹ • start V = start V from
          Fractions.start_fixed _ ⟨_,V.inv_mem ha.1⟩,Subgroup.coe_inv,ha.2] }
  have hl : V ≤ L := by
    rw [← hs,Subgroup.closure_le]
    intro a ha
    have hv := congrArg (fun x : (T.P.B ⧸ V) × V => x.2.val) (he a ha)
    refine ⟨hs ▸ Subgroup.subset_closure ha,?_⟩
    change (R.weight a (start V)*1).val = a at hv
    rwa [mul_one] at hv
  exact fun x => Subtype.ext (hl x.property).2

end CosetSystem

end Parafree.Coherence.Twin

end

/-!
## A Schreier system with finite support for each translation
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

open Metric

theorem coset_weights (V : Subgroup T.P.B) (hV : V.FG) :
    ∃ R : Labelled T.P.B (T.P.B ⧸ V) V,
      (∀ b q, R.act b q = b • q) ∧ (∀ x : V, R.val x.val (start V) = x) := by
  obtain ⟨S,hS⟩ := hV
  obtain ⟨F,hF,h⟩ := T.family_tests false (1 : T.P.B) S.finite_toSet
  let q (x : T.P.B) : T.P.B ⧸ V := QuotientGroup.mk x
  let o := start V
  have hex (z : T.P.B ⧸ V) : ∃ a : T.P.B, q a = z ∧ (z = o → a = 1) := by
    by_cases hz : z = o
    · exact ⟨1,hz.symm,fun _ => rfl⟩
    exact ⟨_,Quotient.out_eq' z,fun h => (hz h).elim⟩
  choose r hr hr' using hex
  have ho : r o = 1 := hr' _ rfl
  let f (x : T.P.B) : (T.P.B ⧸ V) × V :=
    (q x,⟨(r (q x))⁻¹*x,QuotientGroup.eq.mp (hr _)⟩)
  let d (a : T.P.B) (z : T.P.B ⧸ V) : V :=
    ⟨(r (a • z))⁻¹*(a*r z),QuotientGroup.eq.mp
      ((hr _).trans (congrArg (fun w : T.P.B ⧸ V => a • w) (hr z).symm))⟩
  let w (a : T.P.B) (z : T.P.B ⧸ V) : V := if z ∈ q '' F then d a z else 1
  let z (i : T.P.X) : RegularBundle (T := T) V :=
    ⟨fun y => w (T.basis false i) ((T.basis false i)⁻¹ • y),T.basis false i⟩
  let k := T.lift false z
  have hk (i : T.P.X) : k (T.basis false i) = z i := T.lift_basis false z i
  let pr : RegularBundle (T := T) V →* T.P.B :=
    { toFun := SemidirectProduct.right
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : pr.comp k = MonoidHom.id T.P.B := by
    apply T.lift_ext false
    intro i
    rw [MonoidHom.comp_apply,hk]
    rfl
  let R : CosetSystem (T := T) V := ⟨k,DFunLike.congr_fun he⟩
  have hw (i : T.P.X) (y : T.P.B ⧸ V) :
      R.weight (T.basis false i) y = w (T.basis false i) y := by
    change (k (T.basis false i)).left (T.basis false i • y) = _
    rw [hk]
    change w _ ((T.basis false i)⁻¹ • _) = _
    rw [inv_smul_smul]
  have hf : ∀ b, b ∈ R.finiteChanges := by
    apply T.generates false
    intro i
    apply (hF.image q).subset
    intro y hy
    by_contra hn
    exact hy ((hw _ _).trans (if_neg hn))
  let C := R.labelled hf
  refine ⟨C,fun _ _ => rfl,R.base_id (hf := hf) hS ?_⟩
  intro b hb
  have ho' : f 1 = (o,1) := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change (r o)⁻¹ * 1 = 1
    rw [ho,inv_one,one_mul]
  have hq : q b = o := by
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_one,one_mul]
    exact hS ▸ Subgroup.subset_closure hb
  have hh : f b = (o,⟨b,hS ▸ Subgroup.subset_closure hb⟩) := by
    refine Prod.ext hq ?_
    apply Subtype.ext
    change (r (q b))⁻¹*b = b
    rw [hq,ho,inv_one,one_mul]
  have ht := (h b hb).2.2 ((T.P.B ⧸ V) × V) f C.move
  have hp : C.move b (f 1) = f (b • (1 : T.P.B)) := by
    apply ht
    intro i a ha _
    let x := T.basis false i
    apply Prod.ext
    · rfl
    change R.weight (T.basis false i) (q a) * (f a).2 = _
    rw [hw,show w (T.basis false i) (q a) = d x (q a) from if_pos ⟨a,ha,rfl⟩]
    apply Subtype.ext
    change ((r (q (x*a)))⁻¹*(x*r (q a))) * ((r (q a))⁻¹*a) =
      (r (q (x*a)))⁻¹*(x*a)
    simp only [mul_assoc,mul_inv_cancel_left]
  change C.move b (f 1) = f (b*1) at hp
  rw [ho',mul_one,hh] at hp
  exact hp

end Parafree.Coherence.Twin

end

/-!
## Inducing an action from a free factor and taking invariant complements
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

namespace Labelled

variable (R : Labelled B X A) (S : Labelled A Y L)

def inducedPerm (b : B) : Equiv.Perm (X × Y) where
  toFun p := (R.act b p.1,S.act (R.val b p.1) p.2)
  invFun p := (R.act b⁻¹ p.1,S.act (R.val b⁻¹ p.1) p.2)
  left_inv := by
    rintro ⟨x,y⟩
    simp [R.inv]
  right_inv := by
    rintro ⟨x,y⟩
    have hh := R.inv b⁻¹ x
    rw [inv_inv] at hh
    dsimp only
    rw [hh]
    simp

def induce : Labelled B (X × Y) L where
  act :=
    { toFun := R.inducedPerm S
      map_one' := by
        apply Equiv.ext
        rintro ⟨x,y⟩
        change (R.act 1 x,S.act (R.val 1 x) y) = (x,y)
        simp [R.one]
      map_mul' := by
        intro a b
        apply Equiv.ext
        rintro ⟨x,y⟩
        change (R.act (a*b) x,S.act (R.val (a*b) x) y) =
          (R.act a (R.act b x),S.act (R.val a (R.act b x)) (S.act (R.val b x) y))
        rw [R.mul,map_mul,map_mul]
        rfl }
  val b p := S.val (R.val b p.1) p.2
  mul a b p := by rw [R.mul,S.mul];rfl
  finite b := by
    let E := ⋃ x ∈ {x | R.val b x ≠ 1}, {y | S.val (R.val b x) y ≠ 1}
    have he : E.Finite := (R.finite b).biUnion fun x _ => S.finite _
    refine ((R.finite b).prod he).subset ?_
    rintro ⟨x,y⟩ h
    have hx : R.val b x ≠ 1 := fun e => h (by rw [e,S.one])
    exact ⟨hx,Set.mem_biUnion hx h⟩

variable (V : Set X)

def part (hv : ∀ b x, x ∈ V → R.act b x ∈ V) : Labelled B V A where
  act :=
    { toFun := fun b =>
        { toFun := fun x => ⟨R.act b x.val,hv _ _ x.property⟩
          invFun := fun x => ⟨R.act b⁻¹ x.val,hv _ _ x.property⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp) }
      map_one' := by
        apply Equiv.ext
        intro x
        exact Subtype.ext (show R.act 1 x.val = x.val by rw [map_one];rfl)
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro x
        apply Subtype.ext
        exact show R.act (a*b) x.val = R.act a (R.act b x.val) by rw [map_mul];rfl }
  val b x := R.val b x.val
  mul a b x := R.mul _ _ _
  finite b := (R.finite b).preimage (Set.injOn_of_injective Subtype.val_injective)

def regular (B L : Type u) [Group B] [Group L] : Labelled B (ℕ × B) L where
  act :=
    { toFun := fun b => Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft b)
      map_one' := by ext x <;> simp
      map_mul' := by intros;ext x <;> simp [mul_assoc] }
  val _ _ := 1
  mul _ _ _ := (one_mul _).symm
  finite _ := by simp

end Labelled

end Parafree.Coherence.Metric

end

/-!
## Bounding a change of coordinates between actions with finite supports
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

omit [Group L] in
theorem orbit_bound [Group.FG A] (p : A →* Equiv.Perm X) (v : X → L)
    (h : ∀ a : A, {x | v (p a x) ≠ v x}.Finite) {E : Set L} (he : E.Finite)
    (ht : ∀ x, ∃ a : A, v (p a x) ∈ E) : (Set.range v).Finite := by
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG A)
  let F (a : A) := v '' {x | v (p a x) ≠ v x}
  let U := E ∪ ⋃ a ∈ (S : Set A), F a ∪ F a⁻¹
  have hf : U.Finite := he.union (S.finite_toSet.biUnion fun a _ =>
    ((h a).image _).union ((h a⁻¹).image _))
  apply hf.subset
  rintro _ ⟨x,rfl⟩
  by_contra hn
  let ok (a : A) := ∀ y, v y = v x → v (p a y) = v x
  have hm {a b : A} (ha : ok a) (hb : ok b) : ok (a*b) := by
    intro y hy
    rw [map_mul,Equiv.Perm.mul_apply,ha _ (hb y hy)]
  let K : Subgroup A :=
    { carrier := {a | ok a ∧ ok a⁻¹}
      one_mem' := by
        have h1 : ok 1 := fun y hy => by rw [map_one];exact hy
        exact ⟨h1,by rw [inv_one];exact h1⟩
      inv_mem' := fun {a} h => ⟨h.2,by rw [inv_inv];exact h.1⟩
      mul_mem' := fun {a b} ha hb => ⟨hm ha.1 hb.1,by rw [mul_inv_rev];exact hm hb.2 ha.2⟩ }
  have ho {a : A} (hu : F a ⊆ U) : ok a := by
    intro y hy
    by_contra hh
    exact hn (hu ⟨y,fun e => hh (e.trans hy),hy⟩)
  have hk : (⊤ : Subgroup A) ≤ K := by
    rw [← hS,Subgroup.closure_le]
    intro a ha
    have hu : F a ∪ F a⁻¹ ⊆ U :=
      fun _ h => Or.inr (Set.mem_biUnion ha h)
    exact ⟨ho (Set.subset_union_left.trans hu),ho (Set.subset_union_right.trans hu)⟩
  obtain ⟨a,ha⟩ := ht x
  have eq := (hk (Subgroup.mem_top a)).1 x rfl
  rw [eq] at ha
  exact hn (Or.inl ha)

theorem Labelled.gauge_finite [Group.FG A] (R : Labelled A X L) (S : Labelled A Y L)
    (e : X ≃ Y) (v : X → L)
    (hm : ∀ a x, v (R.act a x) = S.val a (e x) * v x * (R.val a x)⁻¹)
    {E : Set L} (he : E.Finite) (ht : ∀ x, ∃ a, v (R.act a x) ∈ E) :
    (Set.range v).Finite := by
  refine orbit_bound R.act v ?_ he ht
  intro a
  apply ((R.finite a).union ((S.finite a).preimage (Set.injOn_of_injective e.injective))).subset
  intro x hx
  by_contra hn
  have hu : R.val a x = 1 := Classical.byContradiction fun h => hn (.inl h)
  have hv : S.val a (e x) = 1 := Classical.byContradiction fun h => hn (.inr h)
  exact hx (by rw [hm,hu,hv,one_mul,inv_one,mul_one])

end Parafree.Coherence.Metric

end

/-!
## Equivariant partial identifications and free orbits
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

structure Pairing (R : Bool → Labelled A X L) where
  rel : Bool → X → X → L → Prop
  reverse : ∀ {s x y l}, rel s x y l → rel (!s) y x l⁻¹
  unique : ∀ {s x y z k l}, rel s x y k → rel s x z l → y = z ∧ k = l
  move : ∀ {s x y l}, rel s x y l → ∀ a,
    rel s ((R s).act a x) ((R (!s)).act a y) ((R (!s)).val a y * l * ((R s).val a x)⁻¹)

namespace Pairing

variable {R : Bool → Labelled A X L} (P : Pairing R)

def Spare (s : Bool) (x : X) := ¬ ∃ y k, P.rel s x y k

theorem spare_move {s : Bool} {x : X} (hx : P.Spare s x) (a : A) :
    P.Spare s ((R s).act a x) := by
  rintro ⟨y,k,h⟩
  have hh := P.move h a⁻¹
  rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply] at hh
  exact hx ⟨_,_,hh⟩

def orbitSet (s : Bool) (x : X) := Set.range fun a => (R s).act a x

def Orbits (s : Bool) := {Z : Set X // ∃ x, P.Spare s x ∧ orbitSet (R := R) s x = Z}

theorem orbits_countable [Countable X] (s : Bool) : Countable (P.Orbits s) := by
  have h (z : P.Orbits s) : ∃ x, orbitSet (R := R) s x = z.val := by
    obtain ⟨x,_,hx⟩ := z.property
    exact ⟨x,hx⟩
  choose v hv using h
  have hi : Function.Injective v := fun x y he =>
    Subtype.ext ((hv x).symm.trans ((congrArg _ he).trans (hv y)))
  exact hi.countable

def point {s : Bool} (z : P.Orbits s) := z.property.choose

theorem point_spare {s : Bool} (z : P.Orbits s) : P.Spare s (P.point z) :=
  z.property.choose_spec.1

theorem point_set {s : Bool} (z : P.Orbits s) : orbitSet (R := R) s (P.point z) = z.val :=
  z.property.choose_spec.2

theorem orbit_move {s : Bool} (x : X) (a : A) :
    orbitSet (R := R) s ((R s).act a x) = orbitSet (R := R) s x := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*a,by dsimp only; rw [map_mul];rfl⟩
  rintro ⟨b,rfl⟩
  exact ⟨b*a⁻¹,by dsimp only; rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right]⟩

theorem decompose {s : Bool} {x : X} (hx : P.Spare s x) :
    ∃ (z : P.Orbits s) (a : A), (R s).act a (P.point z) = x := by
  let z : P.Orbits s := ⟨_,x,hx,rfl⟩
  have he : x ∈ orbitSet (R := R) s (P.point z) := by
    rw [P.point_set]
    exact ⟨1,by dsimp only; rw [map_one];rfl⟩
  exact ⟨z,he⟩

def Free : Prop :=
  ∀ s x, P.Spare s x → ∀ a : A, (R s).act a x = x → a = 1

theorem free_unique (hf : P.Free) {s : Bool} {z w : P.Orbits s} {a b : A}
    (h : (R s).act a (P.point z) = (R s).act b (P.point w)) : z = w ∧ a = b := by
  have he : z = w := by
    apply Subtype.ext
    rw [← P.point_set,← P.point_set,← orbit_move (P.point z) a,h,orbit_move]
  subst w
  refine ⟨rfl,(inv_mul_eq_one.mp (hf _ _ (P.point_spare z) (b⁻¹*a) ?_)).symm⟩
  rw [map_mul,Equiv.Perm.mul_apply,h,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

theorem plentiful {s : Bool} (v : ℕ → X) (hv : ∀ i, P.Spare s (v i))
    (hi : ∀ i j a, (R s).act a (v i) = v j → i = j) : Infinite (P.Orbits s) := by
  let f (i : ℕ) : P.Orbits s := ⟨_,v i,hv i,rfl⟩
  apply Infinite.of_injective f
  intro i j hh
  have he : v j ∈ (f j).val := ⟨1,by dsimp only; rw [map_one];rfl⟩
  rw [← hh] at he
  obtain ⟨a,ha⟩ := he
  exact hi i j a ha

end Pairing

end Parafree.Coherence.Metric

end

/-!
## Completing a partial identification on the remaining free orbits
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

namespace Pairing

variable {R : Bool → Labelled A X L} (P : Pairing R) (e : P.Orbits false ≃ P.Orbits true)

def Full (x y : X) (k : L) : Prop :=
  P.rel false x y k ∨ ∃ (z : P.Orbits false) (a : A),
    (R false).act a (P.point z) = x ∧ (R true).act a (P.point (e z)) = y ∧
      (R true).val a (P.point (e z)) * ((R false).val a (P.point z))⁻¹ = k

theorem full_left (x : X) : ∃ y k, P.Full e x y k := by
  by_cases hx : P.Spare false x
  · obtain ⟨z,a,ha⟩ := P.decompose hx
    exact ⟨_,_,Or.inr ⟨z,a,ha,rfl,rfl⟩⟩
  obtain ⟨y,k,hk⟩ := Classical.byContradiction fun h => hx h
  exact ⟨y,k,Or.inl hk⟩

theorem full_right (y : X) : ∃ x k, P.Full e x y k := by
  by_cases hy : P.Spare true y
  · obtain ⟨z,a,ha⟩ := P.decompose hy
    obtain ⟨w,rfl⟩ := e.surjective z
    exact ⟨_,_,Or.inr ⟨w,a,rfl,ha,rfl⟩⟩
  obtain ⟨x,k,hk⟩ := Classical.byContradiction fun h => hy h
  exact ⟨x,_,Or.inl (P.reverse hk)⟩

theorem full_unique (hf : P.Free) {x y z : X} {k l : L}
    (h : P.Full e x y k) (h' : P.Full e x z l) : y = z ∧ k = l := by
  rcases h with h|⟨u,a,rfl,rfl,rfl⟩
  · rcases h' with h'|⟨v,b,rfl,rfl,rfl⟩
    · exact P.unique h h'
    exact (P.spare_move (P.point_spare v) b ⟨_,_,h⟩).elim
  rcases h' with h'|⟨v,b,hb,rfl,rfl⟩
  · exact (P.spare_move (P.point_spare u) a ⟨_,_,h'⟩).elim
  obtain ⟨rfl,rfl⟩ := P.free_unique hf hb
  exact ⟨rfl,rfl⟩

theorem full_injective (hf : P.Free) {x y z : X} {k l : L}
    (h : P.Full e x z k) (h' : P.Full e y z l) : x = y := by
  rcases h with h|⟨u,a,rfl,rfl,rfl⟩
  · rcases h' with h'|⟨v,b,rfl,rfl,rfl⟩
    · exact (P.unique (P.reverse h) (P.reverse h')).1
    exact (P.spare_move (P.point_spare (e v)) b ⟨_,_,P.reverse h⟩).elim
  rcases h' with h'|⟨v,b,rfl,hb,rfl⟩
  · exact (P.spare_move (P.point_spare (e u)) a ⟨_,_,P.reverse h'⟩).elim
  obtain ⟨hh,rfl⟩ := P.free_unique hf hb
  rw [e.injective hh]

theorem full_move {x y : X} {l : L} (h : P.Full e x y l) (a : A) :
    P.Full e ((R false).act a x) ((R true).act a y)
      ((R true).val a y * l * ((R false).val a x)⁻¹) := by
  rcases h with h|⟨u,b,rfl,rfl,rfl⟩
  · exact Or.inl (P.move h a)
  exact Or.inr ⟨u,a*b,by rw [map_mul];rfl,by rw [map_mul];rfl,
    by rw [Labelled.mul,Labelled.mul,mul_inv_rev];simp only [mul_assoc]⟩

theorem match_all [Countable X] (h : ∀ s, Infinite (P.Orbits s)) :
    Nonempty (P.Orbits false ≃ P.Orbits true) := by
  let _ := P.orbits_countable false
  let _ := P.orbits_countable true
  let _ := h false
  let _ := h true
  let _ := Classical.choice (nonempty_denumerable (P.Orbits false))
  let _ := Classical.choice (nonempty_denumerable (P.Orbits true))
  exact ⟨(Denumerable.eqv _).trans (Denumerable.eqv _).symm⟩

end Pairing

end Parafree.Coherence.Metric

end

/-!
## An intertwining permutation using only finitely many labels
-/

noncomputable section

namespace Parafree.Coherence.Metric

open scoped Classical

universe u

variable {B X L A Y Z : Type u} [Group B] [Group L] [Group A]

namespace Pairing

variable {R : Bool → Labelled A X L} (P : Pairing R) (e : P.Orbits false ≃ P.Orbits true)

def Anchored : Prop :=
  ∃ E : Set L, E.Finite ∧ ∀ x y k, P.rel false x y k →
    ∃ a : A, (R true).val a y * k * ((R false).val a x)⁻¹ ∈ E

theorem realization [Countable X] [Group.FG A] (hf : P.Free) (hb : P.Anchored)
    (hi : ∀ s, Infinite (P.Orbits s)) :
    ∃ (p : Equiv.Perm X) (v : X → L), (Set.range v).Finite ∧
      (∀ x y k, P.rel false x y k → p x = y ∧ v x = k) ∧
      ∀ a : A, (R true).move a * liftPerm p v = liftPerm p v * (R false).move a := by
  obtain ⟨e⟩ := P.match_all hi
  choose f v hv using P.full_left e
  have he : Function.Bijective f := by
    refine ⟨fun x y hh => P.full_injective e hf (hv x) (hh.symm ▸ hv y),?_⟩
    intro y
    obtain ⟨x,k,hk⟩ := P.full_right e y
    exact ⟨x,(P.full_unique e hf (hv x) hk).1⟩
  let p := Equiv.ofBijective f he
  have h (a : A) (x : X) :
      p ((R false).act a x) = (R true).act a (p x) ∧
      v ((R false).act a x) = (R true).val a (p x) * v x * ((R false).val a x)⁻¹ :=
    P.full_unique e hf (hv _) (P.full_move e (hv x) a)
  refine ⟨p,v,?_,fun x _ _ h' => P.full_unique e hf (hv x) (Or.inl h'),?_⟩
  · obtain ⟨E,hE,hE'⟩ := hb
    refine (R false).gauge_finite (R true) p v (fun a x => (h a x).2) (hE.insert 1) ?_
    intro x
    have hu : P.Full e x (p x) (v x) := hv x
    rcases hu with hu|⟨z,a,ha,ha',_⟩
    · obtain ⟨a,ha⟩ := hE' x (p x) _ hu
      exact ⟨a,Or.inr ((h a x).2.symm ▸ ha)⟩
    have hz : P.Full e (P.point z) (P.point (e z)) 1 :=
      Or.inr ⟨z,1,by rw [map_one];rfl,by rw [map_one];rfl,by simp [Labelled.one]⟩
    refine ⟨a⁻¹,Or.inl ?_⟩
    rw [← ha,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply]
    exact (P.full_unique e hf (hv _) hz).2
  intro a
  apply Equiv.ext
  rintro ⟨x,b⟩
  simp only [Equiv.Perm.mul_apply,lift_apply,Labelled.move_at,(h a x).1,(h a x).2,
    mul_assoc,inv_mul_cancel_left]

end Pairing

end Parafree.Coherence.Metric

end
