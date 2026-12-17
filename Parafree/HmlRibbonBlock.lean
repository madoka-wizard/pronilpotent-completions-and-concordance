module

public import Parafree.HmlBoundaryLink
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The ribbon block in (20) of §9.5

We use two affine representations modulo 9 with the same reduction
modulo 3. This gives a direct proof of Lemma 9.3 without an Alexander
module calculation.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.RibbonBlock

/-- Affine transformations with invertible slope. -/
@[ext] structure Aff (n : ℕ) where
  slope : (ZMod n)ˣ
  shift : ZMod n

namespace Aff

variable {n : ℕ}

instance : Group (Aff n) where
  one := ⟨1,0⟩
  mul a b := ⟨a.slope * b.slope,a.shift + a.slope.val * b.shift⟩
  inv a := ⟨a.slope⁻¹,-((a.slope⁻¹).val * a.shift)⟩
  mul_assoc a b c := by
    apply Aff.ext
    · exact mul_assoc _ _ _
    · change a.shift + a.slope.val * b.shift + (a.slope * b.slope).val * c.shift =
        a.shift + a.slope.val * (b.shift + b.slope.val * c.shift)
      rw [Units.val_mul]
      ring
  one_mul a := by
    apply Aff.ext
    · exact one_mul _
    · change 0 + 1 * a.shift = a.shift
      rw [one_mul,zero_add]
  mul_one a := by
    apply Aff.ext
    · exact mul_one _
    · change a.shift + a.slope.val * 0 = a.shift
      rw [mul_zero,add_zero]
  inv_mul_cancel a := by
    apply Aff.ext
    · exact inv_mul_cancel _
    · exact neg_add_cancel ((a.slope⁻¹).val * a.shift)

def linear : Aff n →* (ZMod n)ˣ where
  toFun := slope
  map_one' := rfl
  map_mul' _ _ := rfl

theorem shift_mul (a b : Aff n) : (a*b).shift = a.shift + a.slope.val * b.shift := rfl

theorem slope_mul (a b : Aff n) : (a*b).slope = a.slope * b.slope := rfl

def ρ : ZMod 9 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 9 by decide) _

def small : (ZMod 9)ˣ →* (ZMod 3)ˣ := Units.map ρ.toMonoidHom

def reduce : Aff 9 →* Aff 3 where
  toFun a := ⟨small a.slope,ρ a.shift⟩
  map_one' := Aff.ext (map_one small) (map_zero ρ)
  map_mul' a b := by
    apply Aff.ext
    · exact map_mul small _ _
    · change ρ (a.shift + a.slope.val * b.shift) = ρ a.shift + ρ a.slope.val * ρ b.shift
      rw [map_add,map_mul]

theorem mod3 {a b : ZMod 9} (h : 3 * (a - b) = 0) : ρ a = ρ b := by
  have ht : ∀ z : ZMod 9, 3 * z = 0 → ρ z = 0 := by decide +kernel
  exact sub_eq_zero.mp ((map_sub ρ a b).symm.trans (ht _ h))

end Aff


open Aff

def negU : (ZMod 9)ˣ := ⟨-1,-1,by decide,by decide⟩
def twoU : (ZMod 9)ˣ := ⟨2,5,by decide,by decide⟩

theorem same_small : small negU = small twoU := by
  apply Units.ext
  change ρ (-1) = ρ 2
  rw [map_neg,map_one,map_ofNat]
  decide

variable {G : Type} [Group G] {x y u w : G}

/-- Product forms of the two equalities in (20). -/
structure Relations (x y u w : G) : Prop where
  word : w * y = y * u * x
  conjugate : u * w = w * x

theorem transport {H : Type} [Group H] (h : Relations x y u w) (f : G →* H) :
    Relations (f x) (f y) (f u) (f w) := by
  constructor
  · rw [← map_mul,h.word,map_mul,map_mul]
  · rw [← map_mul,h.conjugate,map_mul]

theorem equal_slope {a b c d : Aff 9} (h : Relations a b c d) :
    c.slope = a.slope ∧ d.slope = a.slope * a.slope := by
  have he := congrArg slope h.conjugate
  rw [slope_mul,slope_mul,mul_comm d.slope] at he
  have hu := mul_right_cancel he
  have hw := congrArg slope h.word
  rw [slope_mul,slope_mul,slope_mul,hu,mul_assoc,mul_comm b.slope] at hw
  exact ⟨hu,mul_right_cancel hw⟩

theorem first_constraint {a b c d : Aff 9} (h : Relations a b c d)
    (ha : a.slope = negU) (hb : b.slope = negU) : reduce c = reduce a := by
  obtain ⟨hu,hw⟩ := equal_slope h
  have h1 := congrArg shift h.word
  have h2 := congrArg shift h.conjugate
  rw [shift_mul,shift_mul,shift_mul,slope_mul,hu,hw,ha,hb,Units.val_mul] at h1
  rw [shift_mul,shift_mul,hu,hw,ha,Units.val_mul] at h2
  change d.shift + (-1 * -1) * b.shift = b.shift + -1 * c.shift + (-1 * -1) * a.shift at h1
  change c.shift + -1 * d.shift = d.shift + (-1 * -1) * a.shift at h2
  refine Aff.ext (congrArg small hu) (mod3 ?_)
  calc
    _ = 2 * ((d.shift + (-1 * -1) * b.shift) -
        (b.shift + -1 * c.shift + (-1 * -1) * a.shift)) +
        ((c.shift + -1 * d.shift) - (d.shift + (-1 * -1) * a.shift)) := by ring
    _ = 0 := by rw [h1,h2,sub_self,sub_self,mul_zero,add_zero]

theorem second_constraint {a b c d : Aff 9} (h : Relations a b c d)
    (ha : a.slope = twoU) (hb : b.slope = negU) : reduce b = reduce a := by
  obtain ⟨hu,hw⟩ := equal_slope h
  have h1 := congrArg shift h.word
  have h2 := congrArg shift h.conjugate
  rw [shift_mul,shift_mul,shift_mul,slope_mul,hu,hw,ha,hb,Units.val_mul,Units.val_mul] at h1
  rw [shift_mul,shift_mul,hu,hw,ha,Units.val_mul] at h2
  change d.shift + (2 * 2) * b.shift = b.shift + -1 * c.shift + (-1 * 2) * a.shift at h1
  change c.shift + 2 * d.shift = d.shift + (2 * 2) * a.shift at h2
  refine Aff.ext ?_ (mod3 ?_)
  · change small b.slope = small a.slope
    rw [ha,hb,same_small]
  calc
    _ = ((d.shift + (2 * 2) * b.shift) -
        (b.shift + -1 * c.shift + (-1 * 2) * a.shift)) -
        ((c.shift + 2 * d.shift) - (d.shift + (2 * 2) * a.shift)) - 9*a.shift := by ring
    _ = 0 := by rw [h1,h2,sub_self,sub_self,sub_self,show (9 : ZMod 9) = 0 by decide,
      zero_mul,sub_self]


abbrev F := FreeGroup (Fin 2)

def marked (a b : F) : F →* F := FreeGroup.lift (fun i => if i = 0 then a else b)

theorem marked_zero (a b : F) : marked a b (FreeGroup.of 0) = a := FreeGroup.lift_apply_of

theorem marked_one (a b : F) : marked a b (FreeGroup.of 1) = b := FreeGroup.lift_apply_of

theorem ab_conjugate (h : Relations x y u w) :
    Abelianization.of u = Abelianization.of x := by
  have hm := congrArg (Abelianization.of (G := G)) h.conjugate
  rw [map_mul,map_mul,mul_comm (Abelianization.of w)] at hm
  exact mul_right_cancel hm

theorem marked_bijective {a b c d : F} (h : Relations a b c d)
    (hs : Subgroup.closure {a,b,c} = ⊤) :
    Function.Bijective (Abelianization.map (marked a b)) := by
  apply Orr.Diagram.ab_hopfian
  let image := (Abelianization.map (marked a b)).range
  have ha : Abelianization.of a ∈ image :=
    ⟨Abelianization.of (FreeGroup.of 0),congrArg Abelianization.of (marked_zero a b)⟩
  have hb : Abelianization.of b ∈ image :=
    ⟨Abelianization.of (FreeGroup.of 1),congrArg Abelianization.of (marked_one a b)⟩
  have hc : Abelianization.of c ∈ image := by rwa [ab_conjugate h]
  have he : (⊤ : Subgroup F) ≤ image.comap Abelianization.of := by
    rw [← hs,Subgroup.closure_le]
    exact Set.insert_subset ha (Set.pair_subset_iff.mpr ⟨hb,hc⟩)
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (commutator F) z
  exact he (Subgroup.mem_top g)

def character {a b : F} (e : Function.Bijective (Abelianization.map (marked a b)))
    (s : (ZMod 9)ˣ) : F →* (ZMod 9)ˣ :=
  let k : F →* (ZMod 9)ˣ := FreeGroup.lift fun i => if i = 0 then s else negU
  (Abelianization.lift k).comp ((MulEquiv.ofBijective _ e).symm.toMonoidHom.comp Abelianization.of)

theorem character_of {a b : F} (e : Function.Bijective (Abelianization.map (marked a b)))
    (s : (ZMod 9)ˣ) (i : Fin 2) :
    character e s (marked a b (FreeGroup.of i)) = if i = 0 then s else negU := by
  let k : F →* (ZMod 9)ˣ := FreeGroup.lift fun i => if i = 0 then s else negU
  let E := MulEquiv.ofBijective _ e
  change Abelianization.lift k (E.symm (E (Abelianization.of (FreeGroup.of i)))) = _
  rw [MulEquiv.symm_apply_apply,Abelianization.lift_apply_of]
  exact FreeGroup.lift_apply_of

theorem character_a {a b : F} (e : Function.Bijective (Abelianization.map (marked a b)))
    (s : (ZMod 9)ˣ) : character e s a = s := by
  have h := character_of e s 0
  rw [marked_zero] at h
  exact h

theorem character_b {a b : F} (e : Function.Bijective (Abelianization.map (marked a b)))
    (s : (ZMod 9)ˣ) : character e s b = negU := by
  have h := character_of e s 1
  rw [marked_one] at h
  exact h


theorem same_character {a b c d : F} (h : Relations a b c d)
    (hs : Subgroup.closure {a,b,c} = ⊤)
    (e : Function.Bijective (Abelianization.map (marked a b))) :
    small.comp (character e negU) = small.comp (character e twoU) := by
  have hu (s) : character e s c = character e s a := by
    rw [← Abelianization.lift_apply_of (character e s) c,ab_conjugate h,
      Abelianization.lift_apply_of]
  apply MonoidHom.eq_of_eqOn_dense hs
  rintro i (rfl|rfl|rfl)
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,character_a,character_a,same_small]
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,character_b,character_b]
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hu,hu,character_a,character_a,same_small]

def rep (χ : F →* (ZMod 9)ˣ) (t : Fin 2 → ZMod 9) : F →* Aff 9 :=
  FreeGroup.lift fun i => ⟨χ (FreeGroup.of i),t i⟩

theorem rep_of (χ : F →* (ZMod 9)ˣ) (t : Fin 2 → ZMod 9) (i) :
    rep χ t (FreeGroup.of i) = ⟨χ (FreeGroup.of i),t i⟩ := FreeGroup.lift_apply_of

theorem rep_slope (χ : F →* (ZMod 9)ˣ) (t : Fin 2 → ZMod 9) (g : F) :
    (rep χ t g).slope = χ g := by
  have he : linear.comp (rep χ t) = χ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,rep_of]
    rfl
  exact DFunLike.congr_fun he g

theorem commute_reduction {a b c d : F} (h : Relations a b c d)
    (hs : Subgroup.closure {a,b,c} = ⊤)
    (e : Function.Bijective (Abelianization.map (marked a b))) (t : Fin 2 → ZMod 9)
    (p q : F) : Commute (reduce (rep (character e negU) t p))
      (reduce (rep (character e negU) t q)) := by
  let f := reduce.comp (rep (character e negU) t)
  have he : f = reduce.comp (rep (character e twoU) t) := by
    apply FreeGroup.ext_hom
    intro i
    unfold f
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,rep_of,rep_of]
    exact Aff.ext (DFunLike.congr_fun (same_character h hs e) (FreeGroup.of i)) rfl
  have hc : f c = f a := first_constraint (transport h (rep (character e negU) t))
    (by rw [rep_slope,character_a]) (by rw [rep_slope,character_b])
  have hb : f b = f a := by
    rw [he]
    exact second_constraint (transport h (rep (character e twoU) t))
      (by rw [rep_slope,character_a]) (by rw [rep_slope,character_b])
  have hi : (⊤ : Subgroup F) ≤ (Subgroup.zpowers (f a)).comap f := by
    rw [← hs,Subgroup.closure_le]
    rintro i (rfl|rfl|rfl) <;> change f _ ∈ Subgroup.zpowers (f _) <;>
      first | exact Subgroup.mem_zpowers _ | rw [hb]; exact Subgroup.mem_zpowers _
            | rw [hc]; exact Subgroup.mem_zpowers _
  have hz (z) : f z ∈ Subgroup.zpowers (f a) := hi (Subgroup.mem_top z)
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hz p)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (hz q)
  change Commute (f p) (f q)
  rw [← hi,← hj]
  exact (Commute.refl _).zpow_zpow _ _

theorem obstruction {a b c d : F} (h : Relations a b c d) :
    Subgroup.closure {a,b,c} ≠ ⊤ := by
  intro hs
  have e := marked_bijective h hs
  have hu : small.comp (character e negU) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    let j : Fin 2 := if i = 0 then 1 else 0
    have hij : i ≠ j := by unfold j; split <;> simp_all
    let t : Fin 2 → ZMod 9 := fun k => if k = i then 0 else 1
    have ht := congrArg shift (commute_reduction h hs e t (FreeGroup.of i) (FreeGroup.of j)).eq
    rw [shift_mul,shift_mul,rep_of,rep_of] at ht
    let r (k) := small (character e negU (FreeGroup.of k))
    change ρ (t i) + (r i).val * ρ (t j) = ρ (t j) + (r j).val * ρ (t i) at ht
    rw [show t i = 0 from if_pos rfl,show t j = 1 from if_neg hij.symm,
      map_zero,map_one,zero_add,mul_one,mul_zero,add_zero] at ht
    exact Units.ext ht
  have hx : small (character e negU a) = 1 := DFunLike.congr_fun hu a
  rw [character_a] at hx
  have hn : ρ (-1) = 1 := congrArg Units.val hx
  rw [map_neg,map_one] at hn
  exact (by decide : (-1 : ZMod 3) ≠ 1) hn


theorem image_gen {H : Type} [Group H] (f : G →* H) (hf : Function.Surjective f)
    (hs : Subgroup.closure {x,y,u} = ⊤) :
    Subgroup.closure {f x,f y,f u} = ⊤ := by
  have he := MonoidHom.map_closure f {x,y,u}
  rw [hs,Subgroup.map_top_of_surjective _ hf,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_singleton] at he
  exact he.symm

theorem quotient_two [IsFreeGroup G] (hn : ¬ IsCyclic G) :
    ∃ f : G →* F, Function.Surjective f := by
  classical
  let α := IsFreeGroup.Generators G
  let E := IsFreeGroup.toFreeGroup G
  have h : Nontrivial α := by
    by_contra! ht
    apply hn
    apply E.isCyclic.mpr
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    cases isEmpty_or_nonempty α with
    | inl he =>
      refine ⟨1,top_unique ?_⟩
      rw [← FreeGroup.closure_range_of α,Subgroup.closure_le]
      rintro _ ⟨i,_⟩
      exact isEmptyElim (α := α) i
    | inr he =>
      obtain ⟨i⟩ := he
      refine ⟨FreeGroup.of i,top_unique ?_⟩
      rw [← FreeGroup.closure_range_of α,Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      rw [show j = i from Subsingleton.elim _ _]
      exact Subgroup.mem_zpowers _
  obtain ⟨i,j,hij⟩ := h
  let s : α → Fin 2 := fun z => if z = i then 0 else 1
  have hs : Function.Surjective s := by
    intro z
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
    · exact ⟨i,if_pos rfl⟩
    · exact ⟨j,if_neg hij.symm⟩
  exact ⟨(FreeGroup.map s).comp E.toMonoidHom,(FreeGroup.map_surjective hs).comp E.surjective⟩

/-- Lemma 9.3 for any group generated by x,y,u with the relation (20).
The conclusion applies to every free target, including infinite rank. -/
theorem lemma93 {H : Type} [Group H] [IsFreeGroup H]
    (hs : Subgroup.closure {x,y,u} = ⊤)
    (hr : u = (y*u*x*y⁻¹)*x*(y*u*x*y⁻¹)⁻¹) (f : G →* H) :
    IsCyclic f.range := by
  have h : Relations x y u (y*u*x*y⁻¹) :=
    ⟨inv_mul_cancel_right _ _,eq_mul_inv_iff_mul_eq.mp hr⟩
  by_contra hn
  obtain ⟨g,hg⟩ := quotient_two hn
  let p := g.comp f.rangeRestrict
  exact obstruction (transport h p) (image_gen p (hg.comp f.rangeRestrict_surjective) hs)

end Parafree.Pro.Homology.Revised.RibbonBlock

end
