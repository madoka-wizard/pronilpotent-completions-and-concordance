module

public import Parafree.Controlled
public import Parafree.ProjectiveTree
public import Parafree.Torsion

/-!
# Detecting dimensions zero and one

The freeness implication uses the affine free-module case at the single
prime 2. A nontrivial free group has integral dimension exactly one, with
no finiteness assumption and no almost stability hypothesis.
-/

@[expose] public section

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

universe u

variable {G : Type u} [Group G]

abbrev trivial (G : Type u) [Group G] := Rep.trivial ZCoeff.{u} G ZCoeff.{u}

theorem module_projective_iff_rep (k G : Type u) [CommRing k] [Group G]
    (M : Type u) [AddCommGroup M] [Module k[G] M] :
    Module.Projective k[G] M ↔ Projective (asRep k G M) := by
  constructor
  · intro h
    exact projective_rep k G M
  · intro h
    apply (IsProjective.iff_projective (R := k[G]) M).mpr
    exact (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).symm.toAdjunction
      |>.projective_of_map_projective (ModuleCat.of k[G] M) h

theorem dimension_one_iff (G : Type u) [Group G] :
    HasProjectiveDimensionLT (trivial G) 2 ↔
      Module.Projective (ZCoeff.{u})[G] (I G) := by
  have he := shortExact ZCoeff G (exact_trivial (G := G) ZCoeff)
    (I G).injective_subtype (toBase_surjective _ _)
  have hc : HasProjectiveDimensionLT (asRep ZCoeff G (Base ZCoeff G)) 2 ↔
      HasProjectiveDimensionLT (asRep ZCoeff G (I G)) 1 :=
    he.hasProjectiveDimensionLT_X₃_iff 0 (projective_rep ZCoeff G (ZCoeff.{u})[G])
  rw [module_projective_iff_rep, projective_iff_hasProjectiveDimensionLT_one, ← hc]
  exact ⟨fun _ => hasProjectiveDimensionLT_of_iso (baseIso ZCoeff G).symm 2,
    fun _ => hasProjectiveDimensionLT_of_iso (baseIso ZCoeff G) 2⟩

theorem finite_of_trivial_projective (h : Projective (trivial G)) :
    Finite (⊤ : Subgroup G) := by
  have hh := (module_projective_iff_rep ZCoeff G (Base ZCoeff G)).mpr
    (Projective.of_iso (baseIso ZCoeff G).symm h)
  obtain ⟨s,hs⟩ := Module.projective_lifting_property (toBase ZCoeff G)
    (LinearMap.id : Base ZCoeff G →ₗ[(ZCoeff.{u})[G]] Base ZCoeff G)
    (toBase_surjective _ _)
  let e := baseOne ZCoeff.{u} G
  apply finite_stabilizer_of_sum (s e) (DFunLike.congr_fun hs e)
  intro g _
  have hx : unitVec ZCoeff g • e = e := by
    change Relative.augmentation ZCoeff G (unitVec ZCoeff g) * 1 = (1 : ZCoeff.{u})
    rw [augmentation_unitVec, one_mul]
  exact (map_smul s (unitVec ZCoeff g) e).symm.trans (congrArg s hx)

theorem dimension_zero [Subsingleton G] : projectiveDimension (trivial G) = 0 := by
  apply (projectiveDimension_eq_zero_iff _).mpr
  refine ⟨inferInstance, fun h => ?_⟩
  have he : 𝟙 (trivial G) = 0 := h.eq_zero_of_src _
  exact one_ne_zero (show (1 : ZCoeff.{u}) = 0 from
    congrArg (fun f : trivial G ⟶ trivial G => f.hom (1 : ZCoeff.{u})) he)

theorem dimension_one [Nontrivial G] [IsFreeGroup G] :
    projectiveDimension (trivial G) = 1 := by
  have ht : IsFreeGroup (⊤ : Subgroup G) :=
    IsFreeGroup.ofMulEquiv (Subgroup.topEquiv (G := G)).symm
  have hd := (dimension_one_iff G).mpr (projective_ideal ZCoeff (⊤ : Subgroup G))
  have hl : ¬ HasProjectiveDimensionLT (trivial G) 1 := by
    intro h
    have hfin := finite_of_trivial_projective
      (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    exact top_ne_bot (noFiniteSubgroups_free _ hfin)
  have he := le_antisymm ((projectiveDimension_le_iff (trivial G) 1).mpr hd)
    ((projectiveDimension_ge_iff (trivial G) 1).mpr hl)
  simpa using he

theorem free_of_dimension_at_most_one (hf : NoFiniteSubgroups G)
    (ht : AffineAlmostStability.{u,u} G 2)
    (hd : HasProjectiveDimensionLT (trivial G) 2) : IsFreeGroup G := by
  let _ := (dimension_one_iff G).mp hd
  exact free_of_projective_ideal hf ht

end Parafree.Bounds
