module

public import Parafree.Characters
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Parafree.HmlQuadratic
public import Parafree.HmlSimplicialGroups
public import Mathlib.Tactic.Group
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## An alternating lift of the commutator and its canonical action
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

/-- An alternating pairing lifting the commutator. The last axiom writes
the action of y on u as p(y,r(u))u. -/
structure Exterior (F E : Type) [Group F] [Group E] where
  r : E →* F
  p : F → F → E
  degree (x y : F) : r (p x y) = ⁅x,y⁆
  diag (x : F) : p x x = 1
  skew (x y : F) : p x y = (p y x)⁻¹
  comm (u v : E) : p (r u) (r v) = ⁅u,v⁆
  law (x y z : F) : p x (y*z) = p x y * (p y (r (p x z)) * p x z)

namespace Exterior

variable {F E : Type} [Group F] [Group E] (P : Exterior F E)

def act (x : F) (e : E) := P.p x (P.r e) * e

theorem inner (u e : E) : P.act (P.r u) e = u * e * u⁻¹ := by
  rw [act,P.comm,commutatorElement_def,inv_mul_cancel_right]

theorem act_mul (x : F) (e f : E) : P.act x (e*f) = P.act x e * P.act x f := by
  change P.p x (P.r (e*f)) * (e*f) = (P.p x (P.r e)*e) * (P.p x (P.r f)*f)
  rw [map_mul,P.law,P.comm,commutatorElement_def]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem one_act (e : E) : P.act 1 e = e := by
  simpa only [map_one,one_mul,inv_one,mul_one] using P.inner 1 e

theorem act_one (x : F) : P.act x 1 = 1 := by
  have he := P.act_mul x 1 1
  rw [one_mul] at he
  exact (mul_left_cancel ((mul_one _).trans he)).symm

theorem act_inv (x : F) (e : E) : P.act x e⁻¹ = (P.act x e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← P.act_mul,inv_mul_cancel,P.act_one])

theorem p_right (x y z : F) : P.p x (y*z) = P.p x y * P.act y (P.p x z) :=
  P.law x y z

theorem p_left (x y z : F) : P.p (x*y) z = P.act x (P.p y z) * P.p x z := by
  rw [P.skew,P.p_right,mul_inv_rev,← P.act_inv,← P.skew y z,← P.skew x z]

theorem mul_act (x y : F) (e : E) : P.act (x*y) e = P.act x (P.act y e) := by
  change P.p (x*y) (P.r e) * e = P.act x (P.p y (P.r e) * e)
  rw [P.p_left,P.act_mul,mul_assoc]
  rfl

theorem degree_act (x : F) (e : E) : P.r (P.act x e) = x * P.r e * x⁻¹ := by
  rw [act,map_mul,P.degree,commutatorElement_def,inv_mul_cancel_right]

def action : F →* MulAut E where
  toFun x :=
    { toFun := P.act x
      invFun := P.act x⁻¹
      left_inv := fun e => by rw [← P.mul_act,inv_mul_cancel,P.one_act]
      right_inv := fun e => by rw [← P.mul_act,mul_inv_cancel,P.one_act]
      map_mul' := P.act_mul x }
  map_one' := MulEquiv.ext P.one_act
  map_mul' x y := MulEquiv.ext (P.mul_act x y)

theorem p_one (x : F) : P.p x 1 = 1 := by
  simpa only [act,map_one,mul_one] using P.act_one x

theorem one_p (x : F) : P.p 1 x = 1 := by rw [P.skew,P.p_one,inv_one]

theorem p_zpow {x y : F} (h : P.p x y = 1) (i : ℤ) : P.p x (y^i) = 1 := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero,P.p_one]
  | succ i ih => rw [zpow_add,zpow_one,P.p_right,h,P.act_one,ih,mul_one]
  | pred i ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,P.p_right,ih,one_mul]
    have he := P.p_right x y⁻¹ y
    rw [inv_mul_cancel,P.p_one,h,P.act_one,mul_one] at he
    rw [← he,P.act_one]

theorem powers (x : F) (i j : ℤ) : P.p (x^i) (x^j) = 1 := by
  have h : P.p (x^i) x = 1 := by rw [P.skew,P.p_zpow (P.diag _),inv_one]
  exact P.p_zpow h _

theorem lift_left (a : F) (u : E) : P.p a (P.r u) = P.act a u * u⁻¹ := by
  rw [act,mul_inv_cancel_right]

theorem central {u : E} (h : P.r u = 1) (v : E) : Commute u v := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← P.comm,h,P.one_p]

end Exterior

end Parafree.Pro.Homology.Kan

end

/-!
## Adjoining an element of prescribed degree without changing the existing pairing
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

namespace Exterior

variable {F E : Type} [Group F] [Group E] (P : Exterior F E) (x : F)

def power (x : F) : Multiplicative ℤ →* F where
  toFun n := x ^ n.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

abbrev Adj := E ⋊[P.action.comp (power x)] Multiplicative ℤ
abbrev old : E →* P.Adj x := SemidirectProduct.inl
abbrev new : Multiplicative ℤ →* P.Adj x := SemidirectProduct.inr

theorem decompose (u : P.Adj x) : P.old x u.left * P.new x u.right = u :=
  SemidirectProduct.inl_left_mul_inr_right _

def grade : P.Adj x →* F where
  toFun u := P.r u.left * power x u.right
  map_one' := by simp
  map_mul' u v := by
    change P.r (u.left * P.act (power x u.right) v.left) * power x (u.right * v.right) = _
    rw [map_mul,P.degree_act,map_mul]
    simp only [mul_assoc,inv_mul_cancel_left]

theorem grade_old (e : E) : P.grade x (P.old x e) = P.r e := by
  change P.r e * power x 1 = _
  rw [map_one,mul_one]

theorem grade_new (i : Multiplicative ℤ) : P.grade x (P.new x i) = power x i := by
  change P.r 1 * power x i = _
  rw [map_one,one_mul]

theorem new_act (e : E) (i : Multiplicative ℤ) :
    P.old x (P.act (power x i) e) = P.new x i * P.old x e * (P.new x i)⁻¹ := by
  rw [← map_inv]
  exact SemidirectProduct.inl_aut i e

theorem grade_act (e : E) (u : P.Adj x) :
    P.old x (P.act (P.grade x u) e) = u * P.old x e * u⁻¹ := by
  change P.old x (P.act (P.r u.left * power x u.right) e) = _
  rw [P.mul_act,P.inner,map_mul,map_mul,map_inv,P.new_act]
  conv_rhs => rw [← P.decompose x u,mul_inv_rev]
  simp only [mul_assoc]

def Good (u v : P.Adj x) : Prop :=
  P.old x (P.p (P.grade x u) (P.grade x v)) = ⁅u,v⁆

theorem good_rev {u v : P.Adj x} (h : P.Good x u v) : P.Good x v u := by
  rw [Good,P.skew,map_inv,show P.old x (P.p (P.grade x u) (P.grade x v)) = _ from h,
    commutatorElement_inv]

theorem good_mul {u v w : P.Adj x} (hv : P.Good x u v) (hw : P.Good x u w) :
    P.Good x u (v*w) := by
  unfold Good at *
  rw [map_mul,P.p_right,map_mul,P.grade_act,hv,hw,commutatorElement_mul_right_eq_mul_conj]
  simp only [mul_assoc]

theorem good_old (a b : E) : P.Good x (P.old x a) (P.old x b) := by
  rw [Good,P.grade_old,P.grade_old,P.comm,map_commutatorElement]

theorem good_both (a : E) (i : Multiplicative ℤ) :
    P.Good x (P.new x i) (P.old x a) := by
  rw [Good,P.grade_new,P.grade_old,P.lift_left,map_mul,map_inv,P.new_act,commutatorElement_def]

theorem good_new (i j : Multiplicative ℤ) :
    P.Good x (P.new x i) (P.new x j) := by
  rw [Good,P.grade_new,P.grade_new]
  change P.old x (P.p (x^i.toAdd) (x^j.toAdd)) = _
  rw [P.powers,map_one,← map_commutatorElement,commutatorElement_eq_one_iff_mul_comm.mpr
    (mul_comm _ _),map_one]

theorem good_all (u v : P.Adj x) : P.Good x u v := by
  rw [← P.decompose x u,← P.decompose x v]
  exact P.good_mul x
    (P.good_rev x (P.good_mul x (P.good_old x _ _) (P.good_rev x (P.good_both x _ _))))
    (P.good_rev x (P.good_mul x (P.good_both x _ _) (P.good_new x _ _)))

def adjoin : Exterior F (P.Adj x) where
  r := P.grade x
  p a b := P.old x (P.p a b)
  degree a b := (P.grade_old x _).trans (P.degree a b)
  diag a := by rw [P.diag,map_one]
  skew a b := by rw [P.skew,map_inv]
  comm u v := P.good_all x u v
  law a b c := by rw [P.law,map_mul,map_mul,P.grade_old]

theorem adjoin_contains : x ∈ (P.adjoin x).r.range :=
  ⟨P.new x (Multiplicative.ofAdd 1),(P.grade_new x _).trans (zpow_one _)⟩

end Exterior

end Parafree.Pro.Homology.Kan

end

/-!
## Injectivity on products of an alternating commutator lift over a free group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

namespace Exterior

variable {F E : Type} [Group F] [Group E] (P : Exterior F E)

def generated := Subgroup.closure (Set.range fun t : F × F => P.p t.1 t.2)

def portion (s : Finset F) := Subgroup.closure {z | ∃ a ∈ s, ∃ b ∈ s, P.p a b = z}

theorem portion_mono {s t : Finset F} (h : s ⊆ t) : P.portion s ≤ P.portion t := by
  apply Subgroup.closure_mono
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact ⟨a,h ha,b,h hb,rfl⟩

theorem finite_support {z : E} (hz : z ∈ P.generated) : ∃ s, z ∈ P.portion s := by
  classical
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨⟨a,b⟩,rfl⟩ := hz
    exact ⟨{a,b},Subgroup.subset_closure ⟨a,by simp,b,by simp,rfl⟩⟩
  | one => exact ⟨∅,Subgroup.one_mem _⟩
  | mul u v _ _ hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    exact ⟨s ∪ t,Subgroup.mul_mem _ (P.portion_mono Finset.subset_union_left hs)
      (P.portion_mono Finset.subset_union_right ht)⟩
  | inv u _ hu =>
    obtain ⟨s,hs⟩ := hu
    exact ⟨s,Subgroup.inv_mem _ hs⟩

theorem accommodate (s : Finset F) :
    ∃ (H : Type) (_ : Group H) (Q : Exterior F H) (e : E →* H),
      Function.Injective e ∧ (∀ u, Q.r (e u) = P.r u) ∧ (∀ a b, e (P.p a b) = Q.p a b) ∧
        ∀ x ∈ s, x ∈ Q.r.range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨E,inferInstance,P,MonoidHom.id _,Function.injective_id,
      fun _ => rfl,fun _ _ => rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨H,hH,Q,e,he,hr,hp,hs⟩ := ih
    refine ⟨Q.Adj a,inferInstance,Q.adjoin a,(Q.old a).comp e,
      SemidirectProduct.inl_injective.comp he,fun u => (Q.grade_old a (e u)).trans (hr u),
      fun x y => congrArg (Q.old a) (hp x y),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Q.adjoin_contains _
    obtain ⟨u,hu⟩ := hs x hx
    exact ⟨Q.old a u,(Q.grade_old a u).trans hu⟩

theorem split [IsFreeGroup F] : ∃ s : P.r.range →* E, ∀ a, P.r (s a) = a.val := by
  choose v hv using P.r.rangeRestrict_surjective
  let t (i : IsFreeGroup.Generators P.r.range) := v (IsFreeGroup.of i)
  let s := IsFreeGroup.lift t
  have he : P.r.rangeRestrict.comp s = MonoidHom.id _ := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show s = IsFreeGroup.lift t from rfl,IsFreeGroup.lift_of]
    exact hv _
  exact ⟨s,fun a => congrArg Subtype.val (DFunLike.congr_fun he a)⟩

theorem portion_injective [IsFreeGroup F] {s : Finset F} (h : ∀ a ∈ s, a ∈ P.r.range)
    {z : E} (hz : z ∈ P.portion s) (he : P.r z = 1) : z = 1 := by
  obtain ⟨t,ht⟩ := P.split
  let f := t.comp P.r.rangeRestrict
  have hs : P.portion s ≤ f.eqLocus (MonoidHom.id _) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    let x : P.r.range := ⟨a,h a ha⟩
    let y : P.r.range := ⟨b,h b hb⟩
    change t (P.r.rangeRestrict (P.p a b)) = P.p a b
    have hr : P.r.rangeRestrict (P.p a b) = ⁅x,y⁆ := Subtype.ext (P.degree _ _)
    rw [hr,map_commutatorElement,← P.comm,ht,ht]
  have hk : P.r.rangeRestrict z = 1 := Subtype.ext he
  have hv : t (P.r.rangeRestrict z) = z := hs hz
  exact hv.symm.trans ((congrArg t hk).trans (map_one _))

theorem injective [IsFreeGroup F] {z : E} (hz : z ∈ P.generated) (he : P.r z = 1) : z = 1 := by
  obtain ⟨s,hs⟩ := P.finite_support hz
  obtain ⟨H,hH,Q,e,hi,hr,hp,ht⟩ := P.accommodate s
  have hk : P.portion s ≤ (Q.portion s).comap e := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact Subgroup.subset_closure ⟨a,ha,b,hb,(hp a b).symm⟩
  exact hi ((Q.portion_injective ht (z := e z) (hk hs) ((hr z).trans he)).trans (map_one e).symm)

end Exterior

end Parafree.Pro.Homology.Kan

end

/-!
## Diagonal and polarization of a pairing on a crossed module
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

structure Braiding (F E : Type) [Group F] [Group E] where
  r : E →* F
  p : F → F → E
  act : F → E →* E
  degree (a b : F) : r (p a b) = ⁅a,b⁆
  interchange (a : F) (e : E) : p a (r e) = act a e * e⁻¹
  other (a : F) (e : E) : p (r e) a = e * (act a e)⁻¹
  inner (e f : E) : act (r e) f = e*f*e⁻¹
  right (a b c : F) : p a (b*c) = p a b * act b (p a c)
  left (a b c : F) : p (a*b) c = act a (p b c) * p a c

namespace Braiding

variable {F E : Type} [Group F] [Group E] (P : Braiding F E)

def diag (a : F) := P.p a a
def polar (a b : F) := P.p a b * P.p b a

theorem comm (e f : E) : P.p (P.r e) (P.r f) = ⁅e,f⁆ := by
  rw [P.interchange,P.inner,commutatorElement_def]

theorem p_one (a : F) : P.p a 1 = 1 := by
  simpa only [map_one,inv_one,mul_one] using P.interchange a 1

theorem one_p (a : F) : P.p 1 a = 1 := by
  simpa only [map_one,inv_one,mul_one] using P.other a 1

theorem central {e : E} (h : P.r e = 1) (f : E) : Commute e f := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← P.comm,h,P.one_p]

theorem fixed {e : E} (h : P.r e = 1) (a : F) : P.act a e = e :=
  mul_inv_eq_one.mp ((P.interchange a e).symm.trans (by rw [h,P.p_one]))

theorem diag_cycle (a : F) : P.r (P.diag a) = 1 := by
  rw [diag,P.degree]
  simp

theorem polar_cycle (a b : F) : P.r (P.polar a b) = 1 := by
  rw [polar,map_mul,P.degree,P.degree,← commutatorElement_inv,inv_mul_cancel]

theorem polar_symm (a b : F) : P.polar a b = P.polar b a := by
  have h := (P.central (P.polar_cycle a b) (P.p a b)).eq
  unfold polar at h
  rw [mul_assoc] at h
  exact (mul_left_cancel h).symm

theorem polar_mul (a b c : F) : P.polar (a*b) c = P.polar a c * P.polar b c := by
  change P.p (a*b) c * P.p c (a*b) = _
  rw [P.left,P.right,← mul_assoc,mul_assoc _ (P.p a c)]
  change P.act a (P.p b c) * P.polar a c * P.act a (P.p c b) = _
  rw [← (P.central (P.polar_cycle a c) _).eq,mul_assoc,← map_mul]
  exact congrArg (P.polar a c * ·) (P.fixed (P.polar_cycle b c) a)

theorem diag_mul (a b : F) :
    P.diag (a*b) = P.diag a * P.diag b * P.polar a b := by
  change P.p (a*b) (a*b) = _
  rw [P.right,P.left,P.left,map_mul]
  change P.act a (P.p b a) * P.diag a * (P.act a (P.act a (P.diag b)) *
    P.act a (P.p a b)) = _
  rw [P.fixed (P.diag_cycle b),P.fixed (P.diag_cycle b),← mul_assoc,
    ← (P.central (P.diag_cycle a) _).eq,mul_assoc _ _ (P.diag b),
    ← (P.central (P.diag_cycle b) _).eq,← mul_assoc,mul_assoc,← map_mul,
    P.polar_symm a b]
  exact congrArg (P.diag a * P.diag b * ·) (P.fixed (P.polar_cycle b a) a)

theorem diag_inv (a : F) : P.diag a⁻¹ = P.diag a := by
  have h := P.polar_mul a⁻¹ a a
  rw [inv_mul_cancel,show P.polar 1 a = 1 by rw [polar,P.p_one,P.one_p,one_mul]] at h
  have e := P.diag_mul a⁻¹ a
  rw [inv_mul_cancel,show P.diag 1 = 1 by rw [diag,P.p_one],
    eq_inv_of_mul_eq_one_left h.symm] at e
  have hv : P.diag a⁻¹ * P.diag a = P.polar a a := mul_inv_eq_one.mp e.symm
  exact mul_right_cancel hv

theorem diag_r (e : E) : P.diag (P.r e) = 1 := by
  rw [diag,P.comm]
  simp

theorem polar_r (a : F) (e : E) : P.polar a (P.r e) = 1 := by
  rw [polar,P.interchange,P.other,mul_assoc,← mul_assoc _ e,inv_mul_cancel,one_mul,
    mul_inv_cancel]

theorem diag_congr {a b : F} (h : a⁻¹*b ∈ P.r.range) : P.diag a = P.diag b := by
  obtain ⟨e,he⟩ := h
  have hb : a * P.r e = b := by rw [he,mul_inv_cancel_left]
  rw [← hb,P.diag_mul,P.polar_r,P.diag_r,mul_one,mul_one]

end Braiding

end Parafree.Pro.Homology.Kan

end

/-!
## The kernel on products of pairings is generated by diagonals
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

namespace Braiding

variable {F E : Type} [Group F] [Group E] (P : Braiding F E)

def generated := Subgroup.closure (Set.range fun t : F × F => P.p t.1 t.2)
def diagonal := Subgroup.closure (Set.range P.diag)

theorem diagonal_le : P.diagonal ≤ P.r.ker := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,rfl⟩
  exact P.diag_cycle a

instance normal : P.diagonal.Normal := by
  constructor
  intro e he g
  have hc := (P.central (P.diagonal_le he) g).symm.eq
  rwa [hc,mul_inv_cancel_right]

abbrev proj := QuotientGroup.mk' P.diagonal

def induced : E ⧸ P.diagonal →* F := QuotientGroup.lift _ P.r P.diagonal_le

theorem induced_proj (e : E) : P.induced (P.proj e) = P.r e := rfl

theorem proj_diag (a : F) : P.proj (P.diag a) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨a,rfl⟩)

theorem proj_skew (a b : F) : P.proj (P.p a b) = (P.proj (P.p b a))⁻¹ := by
  have h := P.proj_diag (a*b)
  rw [P.diag_mul,map_mul,map_mul,P.proj_diag,P.proj_diag,one_mul,one_mul,
    polar,map_mul] at h
  exact eq_inv_of_mul_eq_one_left h

def alternating : Exterior F (E ⧸ P.diagonal) where
  r := P.induced
  p a b := P.proj (P.p a b)
  degree a b := P.degree _ _
  diag a := P.proj_diag a
  skew a b := P.proj_skew a b
  comm u v := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective P.diagonal u
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective P.diagonal v
    change P.proj (P.p (P.r a) (P.r b)) = ⁅P.proj a,P.proj b⁆
    rw [P.comm,map_commutatorElement]
  law a b c := by
    rw [P.right,map_mul,P.induced_proj,P.interchange,map_mul,map_inv,
      mul_assoc (P.proj (P.act b _)),inv_mul_cancel,mul_one]

theorem diagonal_eq [IsFreeGroup F] (h : P.r.ker ≤ P.generated) :
    P.diagonal = P.r.ker := by
  apply le_antisymm P.diagonal_le
  have he : P.generated ≤ P.alternating.generated.comap P.proj := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Subgroup.subset_closure ⟨(a,b),rfl⟩
  intro e hu
  exact (QuotientGroup.eq_one_iff _).mp
    (P.alternating.injective (z := P.proj e) (he (h hu)) hu)

theorem p_mem (a b : F) : P.p a b ∈ P.generated :=
  Subgroup.subset_closure ⟨(a,b),rfl⟩

theorem comm_mem (e f : E) : ⁅e,f⁆ ∈ P.generated :=
  P.comm e f ▸ P.p_mem (P.r e) (P.r f)

instance normal_generated : P.generated.Normal := by
  constructor
  intro e he g
  simpa only [commutatorElement_def,inv_mul_cancel_right] using
    P.generated.mul_mem (P.comm_mem g e) he

theorem act_mem (a : F) {e : E} (he : e ∈ P.generated) :
    P.act a e ∈ P.generated := by
  have h := P.generated.mul_mem (P.p_mem a (P.r e)) he
  rwa [P.interchange,inv_mul_cancel_right] at h

end Braiding

end Parafree.Pro.Homology.Kan

end

/-!
## The quadratic map on homotopy groups and surjectivity over a free base
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Whitehead

namespace Braiding

variable {F E : Type} [Group F] [Group E] (P : Braiding F E)

/-- Cokernel and kernel, written additively. -/
structure Ends (A V : Type) [AddCommGroup A] [AddCommGroup V] where
  t : F → A
  j : V → E
  mul (a b : F) : t (a*b) = t a + t b
  add (v w : V) : j (v+w) = j v * j w
  sur : Function.Surjective t
  inj : Function.Injective j
  ker (a : F) : t a = 0 ↔ a ∈ P.r.range
  im (e : E) : (∃ v, j v = e) ↔ P.r e = 1

namespace Ends

variable {P} {A V : Type} [AddCommGroup A] [AddCommGroup V] (L : P.Ends A V)

theorem one : L.t 1 = 0 := by
  have he := L.mul 1 1
  rwa [one_mul,eq_comm,add_eq_left] at he

theorem inv (a : F) : L.t a⁻¹ = -(L.t a) :=
  eq_neg_of_add_eq_zero_left (by rw [← L.mul,inv_mul_cancel,L.one])

theorem zero : L.j 0 = 1 := by
  have he := L.add 0 0
  rwa [zero_add,eq_comm,mul_eq_left] at he

def pick (a : A) := (L.sur a).choose

theorem pick_eq (a : A) : L.t (L.pick a) = a := (L.sur a).choose_spec

def quad (a : A) : V := ((L.im _).mpr (P.diag_cycle (L.pick a))).choose

theorem quad_t (a : F) : L.j (L.quad (L.t a)) = P.diag a := by
  refine ((L.im _).mpr (P.diag_cycle (L.pick (L.t a)))).choose_spec.trans ?_
  apply P.diag_congr
  rw [← L.ker,L.mul,L.inv,L.pick_eq,neg_add_cancel]

theorem cross_t (a b : F) :
    L.j (cross L.quad (L.t a) (L.t b)) = P.polar a b := by
  have h : L.quad (L.t (a*b)) =
      L.quad (L.t a) + L.quad (L.t b) + cross L.quad (L.t a) (L.t b) := by
    rw [L.mul,cross]
    abel
  have h' := congrArg L.j h
  rw [L.quad_t,L.add,L.add,L.quad_t,L.quad_t,P.diag_mul] at h'
  exact (mul_left_cancel h').symm

theorem quadratic : Quadratic L.quad where
  neg a := by
    obtain ⟨x,rfl⟩ := L.sur a
    apply L.inj
    rw [← L.inv,L.quad_t,L.quad_t,P.diag_inv]
  add a b c := by
    obtain ⟨x,rfl⟩ := L.sur a
    obtain ⟨y,rfl⟩ := L.sur b
    obtain ⟨z,rfl⟩ := L.sur c
    apply L.inj
    rw [← L.mul,L.add,L.cross_t,L.cross_t,L.cross_t,P.polar_mul]

def whitehead : Gamma A →ₗ[ℤ] V := lift L.quadratic

theorem generator (a : F) : L.j (L.whitehead (gamma (L.t a))) = P.p a a := by
  rw [whitehead,lift_gamma,L.quad_t]
  rfl

def composite : Multiplicative (Gamma A) →* E where
  toFun x := L.j (L.whitehead x.toAdd)
  map_one' := by change L.j (L.whitehead 0) = 1; rw [map_zero,L.zero]
  map_mul' x y := by
    change L.j (L.whitehead (x.toAdd+y.toAdd)) = _
    rw [map_add,L.add]

theorem onto [IsFreeGroup F] (h : P.r.ker ≤ P.generated) :
    Function.Surjective L.whitehead := by
  have hd : P.diagonal ≤ L.composite.range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨Multiplicative.ofAdd (gamma (L.t a)),L.generator a⟩
  rw [P.diagonal_eq h] at hd
  intro v
  obtain ⟨w,hw⟩ := hd (show L.j v ∈ P.r.ker from (L.im _).mp ⟨v,rfl⟩)
  exact ⟨w.toAdd,L.inj hw⟩

end Ends

end Braiding

end Parafree.Pro.Homology.Kan

end

/-!
## The Moore crossed module in degrees one and two
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

namespace Triangle

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]

def D (i : ℕ) (hi : i ≤ 2) : ModB X 2 →* X 1 :=
  QuotientGroup.lift _ (d i) (fun _ hx => mem_Z.mp (B_le X 2 hx) i hi)

@[simp] theorem D_q (i : ℕ) (hi : i ≤ 2) (x : X 2) : D i hi (q x) = d i x := rfl

theorem commute₀ {x y : ModB X 2} (hx : D 0 (by decide) x = 1) (hy : D 1 (by decide) y = 1)
    (hz : D 2 (by decide) x = 1 ∨ D 2 (by decide) y = 1) : Commute x y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (B X 2) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (B X 2) y
  exact pair012 (x := a) (y := b) hx hy hz

theorem commute₁ {x y : ModB X 2} (hx : D 1 (by decide) x = 1) (hy : D 2 (by decide) y = 1)
    (hz : D 0 (by decide) x = 1 ∨ D 0 (by decide) y = 1) : Commute x y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (B X 2) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (B X 2) y
  exact pair120 (x := a) (y := b) hx hy hz

variable (X) in
def cells : Subgroup (ModB X 2) := (D 1 (by decide)).ker ⊓ (D 2 (by decide)).ker

variable (X) in
abbrev E := ↥(cells X)

theorem mem {x : ModB X 2} : x ∈ cells X ↔ D 1 (by decide) x = 1 ∧ D 2 (by decide) x = 1 := Iff.rfl

@[simp] theorem d₁ (z : E X) : D 1 (by decide) z.val = 1 := (mem.mp z.property).1
@[simp] theorem d₂ (z : E X) : D 2 (by decide) z.val = 1 := (mem.mp z.property).2

theorem bound (z : E X) : D 0 (by decide) z.val ∈ B X 1 := by
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (B X 2) z.val
  change q x = z.val at hx
  refine mem_B.mpr ⟨x,fun i hi => ?_,by rw [← hx,D_q]⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact (congrArg (D 1 (by decide)) hx).trans (d₁ z)
  · exact (congrArg (D 2 (by decide)) hx).trans (d₂ z)

def r : E X →* Z X 1 where
  toFun z := ⟨D 0 (by decide) z.val,B_le X 1 (bound z)⟩
  map_one' := Subtype.ext (map_one (D 0 (by decide)))
  map_mul' u v := Subtype.ext (map_mul (D 0 (by decide)) u.val v.val)

@[simp] theorem r_val (z : E X) : (r z).val = D 0 (by decide) z.val := rfl

theorem cls_ker (a : Z X 1) : cls a = 1 ↔ a ∈ (r (X := X)).range := by
  rw [cls_one]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_B.mp h
    exact ⟨⟨q x,mem.mpr ⟨hx 0 (by decide),hx 1 le_rfl⟩⟩,Subtype.ext he⟩
  · rintro ⟨z,rfl⟩
    exact bound z

def j (v : GroupAt X 1) : E X := ⟨v.toMul.val,by
  obtain ⟨x,hx⟩ := cls_surj v.toMul
  rw [← hx,cls_val]
  exact mem.mpr ⟨mem_Z.mp x.property 1 (by decide),mem_Z.mp x.property 2 le_rfl⟩⟩

theorem j_range (z : E X) : (∃ v, j v = z) ↔ r z = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨x,hx⟩ := cls_surj v.toMul
    apply Subtype.ext
    change D 0 (by decide) v.toMul.val = 1
    rw [← hx,cls_val,D_q,mem_Z.mp x.property 0 (by decide)]
  intro h
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (B X 2) z.val
  change q x = z.val at hx
  have ht : x ∈ Z X 2 := by
    refine mem_Z.mpr fun i hi => ?_
    rw [← D_q i hi,hx]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact congrArg Subtype.val h
    · exact d₁ _
    · exact d₂ _
  exact ⟨Additive.ofMul (cls ⟨x,ht⟩),Subtype.ext hx⟩

def u : Z X 1 →* ModB X 2 := q.comp ((s 0).comp (Z X 1).subtype)
def v : Z X 1 →* ModB X 2 := q.comp ((s 1).comp (Z X 1).subtype)
def w (a : Z X 1) := u a * (v a)⁻¹

@[simp] theorem u₀ (a : Z X 1) : D 0 (by decide) (u a) = a.val := ds_zero _
@[simp] theorem u₁ (a : Z X 1) : D 1 (by decide) (u a) = a.val := ds_one _

@[simp] theorem u₂ (a : Z X 1) : D 2 (by decide) (u a) = 1 := by
  change d 2 (s 0 a.val) = 1
  rw [ds_gt (show 0 < 1 by decide) le_rfl,mem_Z.mp a.property 1 le_rfl,map_one]

@[simp] theorem v₀ (a : Z X 1) : D 0 (by decide) (v a) = 1 := by
  change d 0 (s 1 a.val) = 1
  rw [ds_lt (i := 0) (j := 0) le_rfl le_rfl,mem_Z.mp a.property 0 (by decide),map_one]

@[simp] theorem v₁ (a : Z X 1) : D 1 (by decide) (v a) = a.val := ds le_rfl _
@[simp] theorem v₂ (a : Z X 1) : D 2 (by decide) (v a) = a.val := ds' le_rfl _

@[simp] theorem w₀ (a : Z X 1) : D 0 (by decide) (w a) = a.val := by simp [w]
@[simp] theorem w₁ (a : Z X 1) : D 1 (by decide) (w a) = 1 := by simp [w]
@[simp] theorem w₂ (a : Z X 1) : D 2 (by decide) (w a) = a.val⁻¹ := by simp [w]

theorem v_comm (a : Z X 1) (z : E X) : Commute (v a) z.val :=
  commute₀ (v₀ a) (d₁ z) (.inr (d₂ z))

end Triangle

end Parafree.Pro.Homology.Kan

end

/-!
## Identities of the pairing of spherical edges modulo three-dimensional boundaries
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

namespace Triangle

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]

def act (a : Z X 1) : E X →* E X where
  toFun e := ⟨u a * e.val * (u a)⁻¹,by rw [mem]; simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' e f := Subtype.ext (by simp [mul_assoc])

theorem act_val (a : Z X 1) (e : E X) :
    (act a e).val = u a * e.val * (u a)⁻¹ := rfl

theorem w_act (a : Z X 1) (e : E X) :
    w a * e.val * (w a)⁻¹ = (act a e).val := by
  rw [w,act_val,mul_inv_rev,inv_inv,mul_assoc (u a) (v a)⁻¹ e.val,(v_comm a e).inv_left.eq]
  simp only [mul_assoc,inv_mul_cancel_left]

def p (a b : Z X 1) : E X := ⟨⁅u a,w b⁆,by rw [mem]; simp⟩

theorem p_val (a b : Z X 1) : (p a b).val = ⁅u a,w b⁆ := rfl

theorem degree (a b : Z X 1) : r (p a b) = ⁅a,b⁆ := by
  apply Subtype.ext
  rw [r_val,p_val,map_commutatorElement,u₀,w₀]
  rfl

theorem replace_right {G : Type} [Group G] {a b c : G}
    (h : Commute a (b⁻¹*c)) : ⁅a,b⁆ = ⁅a,c⁆ := by
  have he := commutatorElement_mul_right_eq_mul_conj a b (b⁻¹*c)
  rw [mul_inv_cancel_left,commutatorElement_eq_one_iff_commute.mpr h,mul_one,
    mul_inv_cancel_right] at he
  exact he.symm

theorem replace_left {G : Type} [Group G] {a b c : G}
    (h : Commute (a⁻¹*b) c) : ⁅a,c⁆ = ⁅b,c⁆ := by
  have he := congrArg Inv.inv (replace_right h.symm)
  rwa [commutatorElement_inv,commutatorElement_inv] at he

theorem p_r (a : Z X 1) (e : E X) : p a (r e) = act a e * e⁻¹ := by
  apply Subtype.ext
  change ⁅u a,w (r e)⁆ = ⁅u a,e.val⁆
  apply replace_right
  exact (commute₁ (by simp) (u₂ a) (.inl (by simp))).symm

theorem r_p (a : Z X 1) (e : E X) : p (r e) a = e * (act a e)⁻¹ := by
  apply Subtype.ext
  change ⁅u (r e),w a⁆ = e.val * (u a * e.val * (u a)⁻¹)⁻¹
  rw [replace_left (a := u (r e)) (b := e.val) (c := w a)
    (commute₀ (by simp) (w₁ a) (.inl (by simp))),← commutatorElement_inv,
    commutatorElement_def,w_act,act_val,mul_inv_rev,inv_inv]

theorem inner (e f : E X) : act (r e) f = e * f * e⁻¹ := by
  have h : ⁅u (r e),f.val⁆ = ⁅e.val,f.val⁆ :=
    replace_left (commute₀ (by simp) (d₁ f) (.inr (d₂ f)))
  apply Subtype.ext
  rw [commutatorElement_def,commutatorElement_def] at h
  exact mul_right_cancel h

theorem left (a b c : Z X 1) : p (a*b) c = act a (p b c) * p a c := by
  apply Subtype.ext
  rw [p_val,map_mul,commutatorElement_mul_left_eq_conj_mul]
  rfl

theorem w_mul (b c : Z X 1) :
    w (b*c) = w b * (v b * w c * (v b)⁻¹) := by
  simp only [w,map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem move (a b c : Z X 1) :
    ⁅u a,v b * w c * (v b)⁻¹⁆ = (p a c).val := by
  have h : ⁅(v b)⁻¹ * u a * v b,w c⁆ = ⁅u a,w c⁆ := by
    apply replace_left
    exact commute₀ (by simp) (w₁ c) (.inl (by simp))
  have he := congrArg (fun z => v b * z * (v b)⁻¹) h
  change v b * ⁅(v b)⁻¹ * u a * v b,w c⁆ * (v b)⁻¹ =
    v b * (p a c).val * (v b)⁻¹ at he
  rw [conjugate_commutatorElement,(v_comm b _).eq,mul_inv_cancel_right,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at he
  exact he

theorem right (a b c : Z X 1) : p a (b*c) = p a b * act b (p a c) := by
  apply Subtype.ext
  rw [p_val,w_mul,commutatorElement_mul_right_eq_mul_conj,move,
    mul_assoc,mul_assoc,← mul_assoc (w b),w_act]
  rfl

variable (X) in
def pair : Braiding (Z X 1) (E X) where
  r := r
  p := p
  act := act
  degree := degree
  interchange := p_r
  other := r_p
  inner := inner
  left := left
  right := right

variable (X) in
def ends : (pair X).Ends (GroupAt X 0) (GroupAt X 1) where
  t a := Additive.ofMul (cls a)
  j := j
  mul a b := congrArg Additive.ofMul (map_mul cls a b)
  add _ _ := rfl
  sur x := by
    obtain ⟨a,ha⟩ := cls_surj x.toMul
    exact ⟨a,congrArg Additive.ofMul ha⟩
  inj := fun x y h => Additive.toMul.injective (Subtype.ext (congrArg (fun z : E X => z.val) h))
  ker := cls_ker
  im := j_range

end Triangle

end Parafree.Pro.Homology.Kan

end

/-!
## Reduction of a spherical commutator to products of the pairing
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

namespace Triangle

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]

abbrev target (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] :=
  E X ⧸ (pair X).generated

abbrev red : E X →* target X := QuotientGroup.mk' _

theorem red_comm (e f : target X) : e*f = f*e := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (pair X).generated e
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (pair X).generated f
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr ((pair X).comm_mem _ _)

theorem red_p (a b : Z X 1) : red (p a b) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ((pair X).p_mem a b)

theorem red_act (a : Z X 1) (e : E X) : red (act a e) = red e := by
  have he := red_p a (r e)
  rwa [p_r,map_mul,map_inv,mul_inv_eq_one] at he

theorem exchange (a b : Z X 1) :
    u a * v b = (act b⁻¹ (p a b)⁻¹).val * v b * u (b⁻¹ * a * b) := by
  rw [← (v_comm b _).eq,act_val,Subgroup.coe_inv,p_val,commutatorElement_def,w,
    map_mul,map_mul,map_inv]
  group

theorem exchange_cell (a : Z X 1) (e : E X) :
    u a * e.val = (act a e).val * u a := by rw [act_val,inv_mul_cancel_right]

def form (z : ModB X 2) (e : E X) (b a : Z X 1) : Prop :=
  z = e.val * v b * u a

theorem form_exists (z : ModB X 2) (h : D 1 (by decide) z ∈ Z X 1) (k : D 2 (by decide) z ∈ Z X 1) :
    ∃ (e : E X) (b a : Z X 1), form z e b a := by
  let b : Z X 1 := ⟨_,k⟩
  let a := b⁻¹ * (⟨_,h⟩ : Z X 1)
  have he : z * (v b * u a)⁻¹ ∈ cells X := by
    simp [mem,a,b]
  exact ⟨⟨_,he⟩,b,a,by
    change z = z * (v b * u a)⁻¹ * v b * u a
    rw [mul_assoc _ (v b),inv_mul_cancel_right]⟩

theorem form_unique {z : ModB X 2} {e f : E X} {b a d c : Z X 1}
    (h : form z e b a) (k : form z f d c) : e = f := by
  have he := h.symm.trans k
  have hb : b = d := Subtype.ext (by simpa using congrArg (D 2 (by decide)) he)
  subst d
  have ha : a = c := Subtype.ext (by simpa using congrArg (D 1 (by decide)) he)
  subst c
  exact Subtype.ext (mul_right_cancel (mul_right_cancel he))

theorem form_mul {x y : ModB X 2} {e f : E X} {b a d c : Z X 1}
    (h : form x e b a) (k : form y f d c) :
    form (x*y) (e * act a f * act d⁻¹ (p a d)⁻¹) (b*d) (d⁻¹*a*d*c) := by
  rw [form,h,k,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul u _ c]
  simp only [mul_assoc]
  rw [← mul_assoc (u a) f.val,exchange_cell,mul_assoc (act a f).val,
    ← mul_assoc (u a) (v d),exchange,← mul_assoc (v b) (act a f).val,(v_comm b _).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (v b) (act d⁻¹ _).val,(v_comm b _).eq]
  simp only [mul_assoc]

variable {G : Type} [Group G]

/-- On any family with zero vertices, projection to E becomes a
homomorphism modulo the subgroup of pairings. -/
theorem projection (f : G →* ModB X 2) (h : ∀ x, D 1 (by decide) (f x) ∈ Z X 1)
    (k : ∀ x, D 2 (by decide) (f x) ∈ Z X 1) :
    ∃ t : G →* target X, ∀ x (z : E X), f x = z.val → t x = red z := by
  choose e b a he using fun x => form_exists (f x) (h x) (k x)
  refine ⟨{ toFun := fun x => red (e x)
            map_one' := ?_
            map_mul' := ?_ },?_⟩
  · have h₀ : form (f 1) 1 1 1 := by simp [form]
    rw [form_unique (he 1) h₀,map_one]
  · intro x y
    have hh := he (x*y)
    rw [map_mul] at hh
    rw [form_unique hh (form_mul (he x) (he y)),map_mul,map_mul,red_act,red_act,
      map_inv,red_p,inv_one,mul_one]
  · intro x z hx
    exact congrArg red (form_unique (he x) (show form (f x) z 1 1 by simp [form,hx]))

theorem generated_by_p (f : G →* ModB X 2) (h : ∀ x, D 1 (by decide) (f x) ∈ Z X 1)
    (k : ∀ x, D 2 (by decide) (f x) ∈ Z X 1) {x : G} {z : E X} (hx : ab x = 0)
    (he : f x = z.val) : z ∈ (pair X).generated := by
  obtain ⟨t,ht⟩ := projection f h k
  letI : CommGroup (target X) := { (inferInstance : Group (target X)) with mul_comm := red_comm }
  have ho : Abelianization.of x = 1 := congrArg Additive.toMul hx
  have hc := Abelianization.lift_apply_of t x
  rw [ho,map_one,ht x z he] at hc
  exact (QuotientGroup.eq_one_iff _).mp hc.symm

end Triangle

end Parafree.Pro.Homology.Kan

end
