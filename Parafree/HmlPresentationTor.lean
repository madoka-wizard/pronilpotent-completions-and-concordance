module

public import Parafree.HmlDivisionStabilization
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Extension of scalars preserves right exact sequences
-/

noncomputable section

namespace Parafree.Fractions.DScalar

universe u v w z b c

open Submodule

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {X : Type w} [AddCommGroup X] [Module R X] {Y : Type z} [AddCommGroup Y] [Module R Y]
  {Z : Type b} [AddCommGroup Z] [Module R Z] {V : Type c} [AddCommGroup V] [Module D V]


def map (ρ : R →+* D) (f : X →ₗ[R] Y) : Space ρ X →ₗ[D] Space ρ Y :=
  lift ((unit ρ Y).comp f)

@[simp] theorem map_unit (f : X →ₗ[R] Y) (x : X) :
    map ρ f (unit ρ X x) = unit ρ Y (f x) := lift_unit _ _

theorem map_comp (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) :
    map ρ (g.comp f) = (map ρ g).comp (map ρ f) := by
  refine ext fun x => ?_
  rw [map_unit,LinearMap.comp_apply,LinearMap.comp_apply,map_unit,map_unit]

theorem map_surj {f : X →ₗ[R] Y} (hf : Function.Surjective f) :
    Function.Surjective (map ρ f) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← span_unit ρ Y]
  exact span_le.mpr (by
      rintro _ ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨_,map_unit f x⟩)

theorem descend {g : Y →ₗ[R] Z} (hg : Function.Surjective g)
    (l : Y →ₛₗ[ρ] V) (hl : g.ker ≤ l.ker) :
    ∃ m : Z →ₛₗ[ρ] V, ∀ y, m (g y) = l y := by
  refine ⟨(g.ker.liftQ l hl).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap,fun y => ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]

theorem right_exact {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (map ρ f) (map ρ g) := by
  have hc : (map ρ g).comp (map ρ f) = 0 := by
    refine ext fun x => ?_
    rw [LinearMap.comp_apply,map_unit,map_unit,(he (f x)).mpr ⟨x,rfl⟩,map_zero]
    rfl
  intro y
  constructor
  · intro hy
    by_contra hn
    obtain ⟨l,hl,hne⟩ := functional_not_mem
      (show y ∉ LinearMap.range (map ρ f) from hn)
    have hh : g.ker ≤ (l.comp (unit ρ Y)).ker := by
      intro v hv
      obtain ⟨x,rfl⟩ := (he v).mp hv
      exact hl _ ⟨_,map_unit f x⟩
    obtain ⟨m,hm⟩ := descend hg _ hh
    have eq : (lift m).comp (map ρ g) = l := by
      refine ext fun v => ?_
      rw [LinearMap.comp_apply,map_unit,lift_unit,hm]
      rfl
    exact hne (by rw [← eq,LinearMap.comp_apply,hy,map_zero])
  rintro ⟨x,rfl⟩
  exact DFunLike.congr_fun hc x

end Parafree.Fractions.DScalar

end

/-!
## Degree one Tor vanishing on arbitrary presentations
-/

noncomputable section

namespace Parafree.Fractions.DScalar

universe u v w z b c

open Submodule

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {X : Type w} [AddCommGroup X] [Module R X] {Y : Type z} [AddCommGroup Y] [Module R Y]
  {Z : Type b} [AddCommGroup Z] [Module R Z] {V : Type c} [AddCommGroup V] [Module D V]


theorem injection {J : Submodule R X} (h : DualOnto ρ J) :
    Function.Injective (map ρ J.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨l,_,hl⟩ := functional_not_mem (D := D)
    (show x ∉ (⊥ : Submodule D (Space ρ J)) by simpa using hn)
  obtain ⟨f,hf⟩ := h (l.comp (unit ρ J))
  have he : (lift f).comp (map ρ J.subtype) = l := by
    refine ext fun y => ?_
    rw [LinearMap.comp_apply,map_unit,lift_unit]
    exact hf y
  exact hl (by rw [← he,LinearMap.comp_apply,hx,map_zero])

theorem dual_iff_injection {J : Submodule R X} :
    DualOnto ρ J ↔ Function.Injective (map ρ J.subtype) := by
  refine ⟨injection,fun hi l => ?_⟩
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨((lift l).comp r).comp (unit ρ X),fun x => ?_⟩
  change lift l (r (unit ρ X (J.subtype x))) = l x
  rw [← map_unit,← LinearMap.comp_apply r,hr,LinearMap.id_apply,lift_unit]

theorem first_exact {W : Type c} [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} {q : Z →ₗ[R] W}
    (h : DualOnto ρ q.ker) (he : Function.Exact f g) (hq : Function.Exact g q) :
    Function.Exact (map ρ f) (map ρ g) := by
  let r := g.codRestrict q.ker (fun y => (hq (g y)).mpr ⟨y,rfl⟩)
  have hr : Function.Surjective r := by
    intro x
    obtain ⟨y,hy⟩ := (hq _).mp x.property
    exact ⟨y,Subtype.ext hy⟩
  have he' : Function.Exact f r := fun y =>
    (show r y = 0 ↔ g y = 0 from ⟨fun h => congrArg Subtype.val h,
      fun h => Subtype.ext h⟩).trans (he y)
  have eg : g = q.ker.subtype.comp r := rfl
  intro y
  rw [eg,map_comp,LinearMap.comp_apply,map_eq_zero_iff _ (injection h)]
  exact right_exact he' hr y

/-- All presentations may be used, in particular the first terms of every
projective resolution. Exactness here is vanishing of the first homology. -/
def FirstVanishes (ρ : R →+* D) (Z : Type b) [AddCommGroup Z] [Module R Z] : Prop :=
  ∀ {A B C : Type b} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (q : C →ₗ[R] Z),
    Function.Exact f g → Function.Exact g q → Function.Surjective q →
    Function.Exact (map ρ f) (map ρ g)

theorem first_vanishes (h : ∀ {C : Type b} [AddCommGroup C] [Module R C]
    (q : C →ₗ[R] Z), Function.Surjective q → DualOnto ρ q.ker) : FirstVanishes ρ Z :=
  fun _ _ q he hq hs => first_exact (h q hs) he hq

end Parafree.Fractions.DScalar

end

/-!
## Presentation criteria in degrees zero and one
-/

noncomputable section

namespace Parafree.Fractions.DScalar

universe u v w z b c

open Submodule

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {X : Type w} [AddCommGroup X] [Module R X] {Y : Type z} [AddCommGroup Y] [Module R Y]
  {Z : Type b} [AddCommGroup Z] [Module R Z] {V : Type c} [AddCommGroup V] [Module D V]


theorem onto_of_first {B : Type b} [AddCommGroup B] [Module R B]
    (h : FirstVanishes ρ Z) (q : B →ₗ[R] Z) (hq : Function.Surjective q) :
    DualOnto ρ q.ker := by
  apply dual_iff_injection.mpr
  rw [injective_iff_map_eq_zero]
  let f : B →ₗ[R] q.ker := 0
  have he : Function.Exact f q.ker.subtype := fun x => by
    change x.val = 0 ↔ ∃ y, f y = x
    exact ⟨fun hx => ⟨0,Subtype.ext hx.symm⟩,by rintro ⟨y,rfl⟩;rfl⟩
  have hz : map ρ f = 0 := by
    refine ext fun x => ?_
    rw [map_unit,show f x = 0 from rfl,map_zero]
    rfl
  intro x hx
  obtain ⟨y,hy⟩ := (h f _ q he (LinearMap.exact_subtype_ker_map q) hq x).mp hx
  rw [← hy,hz]
  rfl

theorem dense_of_zero (hs : Subsingleton (Space ρ Z))
    (q : X →ₗ[R] Z) (hq : Function.Surjective q) : DualDense ρ q.ker := by
  intro f hf x
  obtain ⟨l,hl⟩ := descend hq f (fun a ha => hf a ha)
  rw [← hl,← lift_unit l,Subsingleton.elim (unit ρ Z _) 0,map_zero]

theorem quotient_zero {i : X →ₗ[R] Y} {q : Y →ₗ[R] Z}
    (hi : Function.Surjective (map ρ i)) (he : Function.Exact i q)
    (hq : Function.Surjective q) : Subsingleton (Space ρ Z) := by
  have hz (x : Space ρ Z) : x = 0 := by
    obtain ⟨y,rfl⟩ := map_surj hq x
    exact (right_exact he hq y).mpr (hi y)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem extend_along {i : X →ₗ[R] Y} (hi : Function.Injective (map ρ i))
    (f : X →ₛₗ[ρ] D) : ∃ l : Y →ₛₗ[ρ] D, ∀ x, l (i x) = f x := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨((lift f).comp r).comp (unit ρ Y),fun x => ?_⟩
  change lift f (r (unit ρ Y (i x))) = f x
  rw [← map_unit,← LinearMap.comp_apply r,hr,LinearMap.id_apply,lift_unit]

end Parafree.Fractions.DScalar

end

/-!
## Passing first homology vanishing to a quotient by a tensor injection
-/

noncomputable section

namespace Parafree.Fractions.DScalar

universe u v w z b c

open Submodule

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {X : Type w} [AddCommGroup X] [Module R X] {Y : Type z} [AddCommGroup Y] [Module R Y]
  {Z : Type b} [AddCommGroup Z] [Module R Z] {V : Type c} [AddCommGroup V] [Module D V]


theorem quotient_onto {B T : Type z} [AddCommGroup B] [Module R B]
    [AddCommGroup T] [Module R T] {i : X →ₗ[R] Y} {q : Y →ₗ[R] T}
    (hy : FirstVanishes ρ Y) (hi : Function.Injective (map ρ i))
    (he : Function.Exact i q) (hq : Function.Surjective q)
    (f : B →ₗ[R] T) (hf : Function.Surjective f) : DualOnto ρ f.ker := by
  let E := (f.coprod (-q)).ker
  have mem (x : B) (y : Y) : (x,y) ∈ E ↔ f x = q y := by
    simp only [E,LinearMap.mem_ker,LinearMap.coprod_apply,LinearMap.neg_apply,
      ← sub_eq_add_neg,sub_eq_zero]
  let a := (LinearMap.fst R B Y).comp E.subtype
  let b := (LinearMap.snd R B Y).comp E.subtype
  have eq (z : E) : f (a z) = q (b z) := (mem _ _).mp z.property
  have ha : Function.Surjective a := by
    intro x
    obtain ⟨y,hh⟩ := hq (f x)
    exact ⟨⟨(x,y),(mem x y).mpr hh.symm⟩,rfl⟩
  have hb : Function.Surjective b := by
    intro y
    obtain ⟨x,hh⟩ := hf (q y)
    exact ⟨⟨(x,y),(mem x y).mpr hh⟩,rfl⟩
  let l := (LinearMap.inr R B Y).comp i
  let j : X →ₗ[R] E := l.codRestrict E (fun x =>
    (mem 0 _).mpr ((map_zero f).trans ((he _).mpr ⟨x,rfl⟩).symm))
  let p : b.ker →ₗ[R] f.ker := (a.comp b.ker.subtype).codRestrict f.ker
    (fun z => show f (a z.val) = 0 by rw [eq,LinearMap.mem_ker.mp z.property,map_zero])
  intro g
  obtain ⟨w,hw⟩ := onto_of_first hy b hb (g.comp p)
  obtain ⟨v,hv⟩ := extend_along hi (w.comp j)
  let d := w - v.comp b
  have hd : a.ker ≤ d.ker := by
    intro z hz
    have hu : q (b z) = 0 := by rw [← eq,LinearMap.mem_ker.mp hz,map_zero]
    obtain ⟨x,hx⟩ := (he _).mp hu
    have hzx : j x = z := Subtype.ext (Prod.ext (LinearMap.mem_ker.mp hz).symm hx)
    change w z - v (b z) = 0
    rw [← hx,hv,LinearMap.comp_apply,hzx,sub_self]
  obtain ⟨u,hu⟩ := descend ha d hd
  refine ⟨u,fun x => ?_⟩
  let z : E := ⟨(x.val,0),(mem _ _).mpr ((LinearMap.mem_ker.mp x.property).trans
    (map_zero q).symm)⟩
  change u (a z) = g x
  rw [hu]
  change w z - v 0 = g x
  rw [map_zero,sub_zero]
  exact hw ⟨z,rfl⟩

end Parafree.Fractions.DScalar

end
