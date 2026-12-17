module

public import Parafree.HmlCyclicResolution
public import Parafree.HmlPropositionSeven
public import Parafree.DimensionOne
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Parafree.HmlTraceExtension
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Parafree.HmlDerivative
public import Parafree.HmlDivisionStabilization
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Restriction of group modules and projectivity
-/

noncomputable section

namespace Parafree.Pro.Dimension

universe u

open CategoryTheory CategoryTheory.Limits Bounds Relative
open scoped MonoidAlgebra

variable {G H k X Y : Type u} [Group G] [Group H] [CommRing k]
  [AddCommGroup X] [Module k[G] X] [AddCommGroup Y] [Module k[G] Y]


def resIso (k X : Type u) [CommRing k] [AddCommGroup X] [Module k[G] X] (i : H →* G) :
    Rep.res i (asRep k G X) ≅ asRep k H (Res k i X) := by
  let e : (Rep.res i (asRep k G X)) ≃ₗ[k] (asRep k H (Res k i X)) :=
    { toFun := Res.of k i
      invFun := (Res.of k i).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => (Res.cast (k := k) (i := i) (X := X) a x).symm }
  exact Rep.mkIso (ρ := (Rep.res i (asRep k G X)).ρ) (σ := (asRep k H (Res k i X)).ρ)
    (Representation.Equiv.mk e (fun g => LinearMap.ext
      (fun x => (Res.vec (k := k) (i := i) (X := X) g x).symm)))

theorem restrict_projective (U : Subgroup G) (hx : Module.Projective k[G] X) :
    Module.Projective k[U] (Res k U.subtype X) := by
  have hp := (module_projective_iff_rep k G X).mp hx
  exact (module_projective_iff_rep k U _).mpr (Projective.of_iso (resIso k X U.subtype)
    ((Rep.resFunctor U.subtype).projective_obj (asRep k G X)))

end Parafree.Pro.Dimension

end

/-!
## Tensoring with a representation projective over the ground ring
-/

noncomputable section

namespace Parafree.Pro.Dimension

universe u

open CategoryTheory CategoryTheory.Limits Bounds Relative
open scoped MonoidAlgebra

variable {G H k X Y : Type u} [Group G] [Group H] [CommRing k]
  [AddCommGroup X] [Module k[G] X] [AddCommGroup Y] [Module k[G] Y]


open MonoidalCategory TensorProduct LinearMap

theorem preserves_inj {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] (ha : Module.Projective k A)
    (f : B →ₗ[k] C) (hf : Function.Injective f) : Function.Injective (f.lTensor A) := by
  classical
  have hh : Function.Injective (f.lTensor (A →₀ k)) := by
    have e (x : TensorProduct k (A →₀ k) B) (i : A) :
        finsuppScalarLeft k C A (f.lTensor _ x) i = f (finsuppScalarLeft k B A x i) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul p y => rw [lTensor_tmul,finsuppScalarLeft_apply_tmul_apply,
          finsuppScalarLeft_apply_tmul_apply,map_smul]
      | add x y hx hy => rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,
          map_add,hx,hy]
    intro x y he
    exact (finsuppScalarLeft k B A).injective (Finsupp.ext (fun i =>
      hf (by rw [← e,← e,he])))
  obtain ⟨j,hj⟩ := Module.projective_def'.mp ha
  have hj' : Function.Injective (j.rTensor B) := by
    apply Function.LeftInverse.injective (g := (Finsupp.linearCombination k (id : A → A)).rTensor B)
    intro x
    rw [← LinearMap.comp_apply,← rTensor_comp,hj,rTensor_id,LinearMap.id_apply]
  apply Function.Injective.of_comp (f := j.rTensor C)
  rw [← coe_comp,rTensor_comp_lTensor,← lTensor_comp_rTensor,coe_comp]
  exact hh.comp hj'

theorem preserves_projective (A : Rep.{u} k G) (ha : Module.Projective k A) :
    (tensorLeft A).PreservesProjectiveObjects := by
  have hh : (ihom A).PreservesEpimorphisms := by
    constructor
    intro B C f hf
    apply (Rep.epi_iff_surjective _).mpr
    intro y
    obtain ⟨l,hl⟩ := Module.projective_lifting_property f.hom.toLinearMap
      (show A →ₗ[k] C from y) ((Rep.epi_iff_surjective _).mp hf)
    exact ⟨l,hl⟩
  exact CategoryTheory.Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (ihom.adjunction A)

end Parafree.Pro.Dimension

end

/-!
## A cohomological dimension bound for modules projective over the ground ring
-/

noncomputable section

namespace Parafree.Pro.Dimension

universe u

open CategoryTheory CategoryTheory.Limits Bounds Relative
open scoped MonoidAlgebra

variable {G H k X Y : Type u} [Group G] [Group H] [CommRing k]
  [AddCommGroup X] [Module k[G] X] [AddCommGroup Y] [Module k[G] Y]


open MonoidalCategory

theorem exact_at (S : ShortComplex (Rep.{u} k G)) :
    S.Exact ↔ Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap := by
  let U := forget₂ (Rep.{u} k G) (ModuleCat.{u} k)
  rw [← ShortComplex.exact_map_iff_of_faithful S U,ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h
    apply Function.Exact.of_comp_of_mem_range _ h
    funext x
    change (S.f ≫ S.g).hom x = 0
    rw [S.zero]
    rfl
  · exact fun h x => (h x).mp

theorem tensor_sequence (A : Rep.{u} k G) (ha : Module.Projective k A)
    {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact) :
    (S.map (tensorLeft A)).ShortExact := by
  have hg := (Rep.epi_iff_surjective S.g).mp hs.epi_g
  refine {
    exact := (exact_at _).mpr ?_
    mono_f := (Rep.mono_iff_injective _).mpr ?_
    epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · exact lTensor_exact A ((exact_at S).mp hs.exact) hg
  · exact preserves_inj ha S.f.hom.toLinearMap ((Rep.mono_iff_injective S.f).mp hs.mono_f)
  · exact LinearMap.lTensor_surjective A (g := S.g.hom.toLinearMap) hg

theorem tensor_dimension (A : Rep.{u} k G) (ha : Module.Projective k A)
    (B : Rep.{u} k G) (n : ℕ) (hb : HasProjectiveDimensionLT B (n+1)) :
    HasProjectiveDimensionLT (A ⊗ B) (n+1) := by
  have hp := preserves_projective A ha
  induction n generalizing B with
  | zero =>
    have h := projective_iff_hasProjectiveDimensionLT_one.mpr hb
    exact projective_iff_hasProjectiveDimensionLT_one.mp ((tensorLeft A).projective_obj B)
  | succ n ih =>
    let f := Projective.π B
    let S := ShortComplex.mk _ _ (kernel.condition f)
    have hs : S.ShortExact := { exact := ShortComplex.exact_kernel f }
    have h₂ : Projective S.X₂ := inferInstanceAs (Projective (Projective.over B))
    apply ((tensor_sequence A ha hs).hasProjectiveDimensionLT_X₃_iff n
      ((tensorLeft A).projective_obj S.X₂)).mpr
    exact ih _ ((hs.hasProjectiveDimensionLT_X₃_iff n h₂).mp hb)

theorem ground_bound (A : Rep.{u} k G) (ha : Module.Projective k A)
    {n : ℕ} (h : HasProjectiveDimensionLT (Rep.trivial k G k) (n+1)) :
    HasProjectiveDimensionLT A (n+1) := by
  have hh : HasProjectiveDimensionLT (A ⊗ 𝟙_ (Rep.{u} k G)) (n+1) :=
    tensor_dimension A ha _ n h
  exact (ρ_ A).symm.retract.hasProjectiveDimensionLT (n+1)

end Parafree.Pro.Dimension

end

/-!
## Descent across a finite index subgroup with a cyclic quotient
-/

noncomputable section

namespace Parafree.Pro.Dimension

universe u

open CategoryTheory CategoryTheory.Limits Bounds Relative
open scoped MonoidAlgebra

variable {G H k X Y : Type u} [Group G] [Group H] [CommRing k]
  [AddCommGroup X] [Module k[G] X] [AddCommGroup Y] [Module k[G] Y]


theorem ground_projective (i : H →* G)
    (hx : Module.Projective k[H] (Res k i X)) : Module.Projective k (asRep k G X) := by
  let _ : Module k X := Module.compHom X (algebraMap k k[G])
  let _ : IsScalarTower k k[G] X := IsScalarTower.of_compHom k k[G] X
  obtain ⟨j,hj⟩ := Module.projective_def'.mp hx
  let r := Finsupp.linearCombination k[H] (id : Res k i X → Res k i X)
  have he : Module.Projective k (Res k i X) :=
    Module.Projective.of_split (j.restrictScalars k) (r.restrictScalars k)
      (LinearMap.ext (fun x => DFunLike.congr_fun hj x))
  exact Module.Projective.of_equiv' (Res.base k i (X := X)).symm

theorem projective_to_dimension (f : X →ₗ[k[G]] Y) (hf : Function.Surjective f)
    (hx : Module.Projective k[G] X) : Module.Projective k[G] f.ker ↔
    HasProjectiveDimensionLT (asRep k G Y) 2 := by
  have hs := shortExact k G (LinearMap.exact_subtype_ker_map f) f.ker.injective_subtype hf
  exact (module_projective_iff_rep k G _).trans
    (projective_iff_hasProjectiveDimensionLT_one.trans
    (hs.hasProjectiveDimensionLT_X₃_iff 0 ((module_projective_iff_rep k G _).mp hx)).symm)

theorem cyclic_dimension {χ : G →* Multiplicative ℤ} (s : Splitting χ)
    (hy : Module.Projective k[χ.ker] (Res k χ.ker.subtype Y)) :
    HasProjectiveDimensionLT (asRep k G Y) 2 := by
  let _ : Module k Y := Module.compHom Y (algebraMap k k[G])
  let _ : IsScalarTower k k[G] Y := IsScalarTower.of_compHom k k[G] Y
  let f := Finsupp.linearCombination k[G] (id : Y → Y)
  have hf : Function.Surjective f := fun y => ⟨Finsupp.single y 1,by
    simp [f,Finsupp.linearCombination_single]⟩
  have hx : Module.Projective k[G] (Y →₀ k[G]) := inferInstance
  exact (projective_to_dimension f hf hx).mp
    (Cyclic.kernel_projective s hx (restrict_projective χ.ker hx) f hf hy)

theorem descent {n : ℕ} (h : HasProjectiveDimensionLT (Rep.trivial k G k) (n+1))
    {U : Subgroup G} [U.FiniteIndex] {χ : U →* Multiplicative ℤ} (hs : Function.Surjective χ)
    (hy : Module.Projective k[χ.ker] (Res k (kernelInclusion χ) Y)) :
    HasProjectiveDimensionLT (asRep k G Y) 2 := by
  have hh := ground_bound _ (ground_projective _ hy) h
  have hi : Module.Projective k[χ.ker] (Res k (U.subtype.comp χ.ker.subtype) Y) := hy
  have hu : Module.Projective k[χ.ker] (Res k χ.ker.subtype (Res k U.subtype Y)) :=
    Module.Projective.of_equiv' (Res.flatten k U.subtype χ.ker.subtype Y).symm
  have hd := cyclic_dimension (Splitting.choose hs) hu
  exact Homology.Revised.Genus.descend_pd U _ (m := 1) hh
    ((resIso k Y U.subtype).retract.hasProjectiveDimensionLT 2)

end Parafree.Pro.Dimension

end

/-!
## Dimension bound for relative augmentation modules of derivative closures
-/

noncomputable section

namespace Parafree.Pro.Dimension

universe u

open CategoryTheory CategoryTheory.Limits Bounds Relative
open scoped MonoidAlgebra

variable {G H k X Y : Type u} [Group G] [Group H] [CommRing k]
  [AddCommGroup X] [Module k[G] X] [AddCommGroup Y] [Module k[G] Y]


open Fractions

variable {α : Type u} [Group.FG G] {e : G →* P α} {p : ℕ} {M : Model G p}

theorem lemma31 (he : Function.Injective e) {U : Subgroup G} [U.FiniteIndex]
    {χ : U →* Multiplicative ℤ} (hs : Function.Surjective χ)
    (hy : Module.Projective k[χ.ker] (Res k (kernelInclusion χ) Y)) :
    HasProjectiveDimensionLT (asRep k G Y) 2 :=
  descent (n := 2) (Homology.local_pd k he) hs hy

theorem relative_dimension (k : Type u) [CommRing k] (h : Compatible e M) (H : Subgroup G) :
    HasProjectiveDimensionLT (asRep k G (Pro.Rel k (dClosure M.act H))) 2 := by
  classical
  rcases subsingleton_or_nontrivial G with ht|ht
  · have hh : Subsingleton (Pro.Rel k (dClosure M.act H)) := by
      have hz (x : Pro.Rel k (dClosure M.act H)) : x = 0 := by
        refine dr_induction (fun z => z = 0) ?_ rfl ?_ ?_ ?_ _
        · intro g
          rw [Subsingleton.elim g 1]
          exact dr_zero _ (Subgroup.one_mem _)
        · intro x y hx hy;rw [hx,hy,zero_add]
        · intro x hx;rw [hx,neg_zero]
        · intro a x hx;rw [hx,smul_zero]
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    have hc : Module.Projective k[G] (Pro.Rel k (dClosure M.act H)) :=
      Module.projective_def.mpr ⟨0,fun _ => Subsingleton.elim _ _⟩
    have h₀ := (module_projective_iff_rep k G _).mp hc
    exact hasProjectiveDimensionLT_of_ge _ 1 2 (by decide)
  obtain ⟨U,_,hf,χ,_,hs,_,hK⟩ := Compatible.tree_projective.{u,u} h H
  exact lemma31 h.injective hs (hK k)

end Parafree.Pro.Dimension

end

/-!
## Finite generation detected by induced augmentation ideals
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}


variable {k : Type v} [CommRing k]

theorem ideal_closure (k : Type v) [CommRing k] (S : Set G) :
    ideal k (Subgroup.closure S) = span k[G] (difference k '' S) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    change x ∈ Subgroup.closure S at hx
    let J := span k[G] (difference k '' S)
    have hz : difference k (1 : G) = 0 := by rw [difference,unitVec_one,sub_self]
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact subset_span ⟨x,hx,rfl⟩
    | one => exact hz.symm ▸ J.zero_mem
    | mul x y _ _ hx hy =>
      rw [difference_mul]
      exact J.add_mem hx (J.smul_mem (unitVec k x) hy)
    | inv x _ hx =>
      have he := difference_mul k x⁻¹ x
      rw [inv_mul_cancel,hz] at he
      rw [eq_neg_of_add_eq_zero_left he.symm]
      exact J.neg_mem (J.smul_mem (unitVec k x⁻¹) hx)
  rintro _ ⟨x,hx,rfl⟩
  exact mem_ideal k (Subgroup.subset_closure hx)

theorem ideal_finite (k : Type v) [CommRing k] (h : H.FG) :
    Module.Finite k[G] (ideal k H) := by
  obtain ⟨S,hs,hf⟩ := (Subgroup.fg_iff H).mp h
  rw [← hs,ideal_closure,Module.Finite.iff_fg]
  exact fg_span (hf.image _)

theorem difference_mem [Nontrivial k] {g : G} :
    difference k g ∈ ideal k H ↔ g ∈ H := by
  refine ⟨fun h => ?_,mem_ideal k⟩
  have he : dr k H g = 0 := (ontoRel_zero (H := H) (delta k ⊤ ⟨g,Subgroup.mem_top _⟩)).mpr h
  simpa only [inv_one,one_mul] using dr_inj ((dr_one k H).trans he.symm)

theorem finite_ideal [Nontrivial k] (h : Module.Finite k[G] (ideal k H)) : H.FG := by
  obtain ⟨s,hs,he⟩ := (fg_span_iff_fg_span_finset_subset (R := k[G])
    (difference k '' (H : Set G))).mp (Module.Finite.iff_fg.mp h)
  obtain ⟨a,ha,hf,hs'⟩ := s.finite_toSet.exists_subset_finite_image_eq hs
  have hh : ideal k H = ideal k (Subgroup.closure a) := by
    rw [ideal_closure,hs'];exact he
  refine (Subgroup.fg_iff H).mpr ⟨a,le_antisymm ((Subgroup.closure_le H).mpr ha) ?_,hf⟩
  intro g hg
  exact (difference_mem (k := k)).mp (hh ▸ mem_ideal k hg)

end Parafree.Pro.Derivative

end

/-!
## Finite generation and the augmentation ideal in Lemma 3.2
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}


variable [Group.FG G]

theorem closure_finite (h : Compatible e M) (H : Subgroup G) : (dClosure M.act H).FG := by
  let k := ZMod p
  let L := dClosure M.act H
  have : Fact p.Prime := ⟨h.prime⟩
  let I := ideal k (⊤ : Subgroup G)
  have hi : Module.Finite k[G] I := ideal_finite _ (Group.fg_def.mp ‹_›)
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' k[G] I
  let q := (ontoRel k L ⊤).comp f
  have hq : Function.Surjective q := (ontoRel_surj k L ⊤).comp hf
  have hp := (Dimension.projective_to_dimension q hq (by infer_instance)).mpr
    (Dimension.relative_dimension k h H)
  have hd := Average.closure_onto h H q hq
  have hk : Module.Finite k[G] q.ker := hd.finite M.faithful hp
  let l := I.subtype.comp (f.comp q.ker.subtype)
  have hr : LinearMap.range l = ideal k L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact (ontoRel_zero (H := L) (f x.val)).mp x.property
    intro x hx
    let y : I := ⟨x,ideal_le k (show L ≤ ⊤ from le_top) hx⟩
    obtain ⟨v,hv⟩ := hf y
    have hv' : v ∈ q.ker := (ontoRel_zero (H := L) (f v)).mpr (by rw [hv];exact hx)
    exact ⟨⟨v,hv'⟩,congrArg Subtype.val hv⟩
  exact finite_ideal (k := k) (H := L) (hr ▸ Module.Finite.range l)

theorem ideal_trivial (k : Type v) [CommRing k] (G : Type u) [Group G] :
    ideal k (⊥ : Subgroup G) = ⊥ := by
  rw [← Subgroup.closure_empty,ideal_closure,Set.image_empty,span_empty]

theorem ideal_onto (h : Compatible e M)
    {X : Type v} [AddCommGroup X] [Module (GroupRing G p) X]
    (f : X →ₗ[GroupRing G p] ideal (ZMod p) (⊤ : Subgroup G))
    (hf : Function.Surjective f) : DualOnto M.ρ f.ker := by
  let q := ontoRel (ZMod p) (dClosure M.act ⊥) ⊤
  have he : (q.comp f).ker = f.ker := by
    ext x
    change q (f x) = 0 ↔ f x = 0
    unfold q
    rw [ontoRel_zero,trivial h.prime,ideal_trivial,mem_bot]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [← he]
  exact Average.closure_onto h ⊥ _ ((ontoRel_surj _ _ _).comp hf)

end Parafree.Pro.Derivative

end
