module

public import Parafree.HmlSurface
public import Parafree.ProTests
import Lean.Elab.Tactic.Omega

/-!
# Splitting the second bar differential over the integers
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Coeff

open Surface groupHomology

variable {G : Type} [Group G]

theorem ab_free (α : Type) [Finite α] : Module.Free ℤ (Ab (P α)) := by
  let _ := Fintype.ofFinite α
  obtain ⟨e⟩ := completion_equiv (FreeGroup.freeGroupCongr (Fintype.equivFin α))
  obtain ⟨a⟩ := (finite_rank_parafree (Fintype.card α)).abelianization
  let b : Ab (P α) ≃+ (Fin (Fintype.card α) → ℤ) :=
    MulEquiv.toAdditive (e.abelianizationCongr.trans a)
  exact Module.Free.of_equiv b.symm.toIntLinearEquiv

theorem h1_free [Module.Free ℤ (Ab G)] : Module.Free ℤ (H1 (Surface.trivial ℤ G)) := by
  let b : H1 (Surface.trivial ℤ G) ≃+ Ab G :=
    (H1AddEquivOfIsTrivial _).trans (TensorProduct.rid ℤ (Ab G)).toAddEquiv
  exact Module.Free.of_equiv b.symm.toIntLinearEquiv

/-- A partial inverse to a differential with projective cokernel and free target. -/
theorem split_aux {R : Type} [CommRing R] {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z]
    [Module.Projective R Y] [Module.Projective R Z]
    (d : X →ₗ[R] Y) (q : Y →ₗ[R] Z) (hq : Function.Surjective q)
    (he : ∀ y, q y = 0 ↔ y ∈ d.range) :
    ∃ t : Y →ₗ[R] X, ∀ x, d (t (d x)) = d x := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let r := LinearMap.id - s.comp q
  have hr (y : Y) : r y ∈ d.range := by
    apply (he (r y)).mp
    change q (y - s (q y)) = 0
    rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self]
  obtain ⟨t,ht⟩ := Module.projective_lifting_property d.rangeRestrict
    (r.codRestrict d.range hr) d.surjective_rangeRestrict
  refine ⟨t, fun x => ?_⟩
  have h : d (t (d x)) = r (d x) :=
    congrArg Subtype.val (LinearMap.congr_fun ht (d x))
  rw [h]
  change d x - s (q (d x)) = d x
  rw [(he _).mpr ⟨x,rfl⟩,map_zero,sub_zero]

abbrev bd (G : Type) [Group G] : (G × G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  (d₂₁ (Surface.trivial ℤ G)).hom

theorem partial_inverse (G : Type) [Group G] [Module.Free ℤ (Ab G)] :
    ∃ t : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ), ∀ x, bd G (t (bd G x)) = bd G x := by
  let A := Surface.trivial ℤ G
  let _ := h1_free (G := G)
  let j := (cycles₁IsoOfIsTrivial A).inv
  let q := H1π A
  let f : (G →₀ ℤ) →ₗ[ℤ] H1 A := q.hom.comp j.hom
  have h : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance y
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective j).mp inferInstance z
    exact ⟨w,rfl⟩
  refine split_aux (bd G) f h ?_
  intro y
  exact H1π_eq_zero_iff (j y)

end Parafree.Pro.Homology.Coeff
