module

public import Parafree.CoinvariantMono
public import Parafree.Transfer
public import Parafree.FreeProjective

/-!
# Simultaneous descent for homology and projective dimension
-/

@[expose] public section

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

universe u

variable {G : Type u} [Group G] {K H : Subgroup G}

def baseIso (k G : Type u) [CommRing k] [Group G] :
    asRep k G (Base k G) ≅ Rep.trivial k G k := by
  let A := asRep k G (Base k G)
  let B := Rep.trivial k G k
  let e : A.ρ.Equiv B.ρ :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a x
        change Relative.augmentation k G (algebraMap k k[G] a) * (show k from x) =
          a * (show k from x)
        rw [aug_coeff]
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        change Relative.augmentation k G (unitVec k g) * (show k from x) = (show k from x)
        rw [augmentation_unitVec, one_mul] }
  exact @Rep.mkIso k G _ _ A B _ _ A.hV2 B.hV2 A.ρ B.ρ e

theorem ideal_control [IsFreeGroup K] (s : Step K H) (h : s.NoFixed) :
    HasProjectiveDimensionLT (asRep ZCoeff G (integral H)) 2 ∧
      Vanishes (asRep ZCoeff G (integral H)) 1 := by
  let A := (ZCoeff.{u})[G]
  let _ := projective_ideal ZCoeff.{u} K
  let _ := projective_rep ZCoeff G (integral K)
  let _ := projective_rep ZCoeff G (integral K × A)
  have he := shortExact ZCoeff G (s.exact ZCoeff) (s.relation_injective ZCoeff)
    (s.present_surjective ZCoeff)
  exact ⟨(he.hasProjectiveDimensionLT_X₃_iff 0
    (show Projective (asRep ZCoeff G (integral K × A)) from inferInstance)).mpr
      (show HasProjectiveDimensionLT (asRep ZCoeff G (integral K)) 1 from inferInstance),
    right_of_mono he (projective (asRep ZCoeff G (integral K)))
      (projective (asRep ZCoeff G (integral K × A))) (mono_relation s h)⟩

theorem controlled_perm [IsFreeGroup K] (s : Step K H) (h : s.NoFixed) :
    Controlled (asRep ZCoeff G (Perm ZCoeff.{u} H)) := by
  let A := (ZCoeff.{u})[G]
  let _ := projective_rep ZCoeff G A
  let I := integral H
  have he : Function.Exact I.subtype I.mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
  have hs := shortExact ZCoeff G he I.injective_subtype I.mkQ_surjective
  obtain ⟨hd,hv⟩ := ideal_control s h
  exact ⟨(hs.hasProjectiveDimensionLT_X₃_iff 1
      (show Projective (asRep ZCoeff G A) from inferInstance)).mpr hd,
    right hs hv (fun n hn => projective (asRep ZCoeff G A) n (by omega))⟩

theorem coprime {J : Subgroup G} [H.FiniteIndex] [J.FiniteIndex]
    (hc : Nat.Coprime H.index J.index)
    (hH : Controlled (asRep ZCoeff G (Perm ZCoeff.{u} H)))
    (hJ : Controlled (asRep ZCoeff G (Perm ZCoeff.{u} J))) :
    Controlled (Rep.trivial ZCoeff.{u} G ZCoeff.{u}) := by
  obtain ⟨i,r,hir⟩ := split_coprime ZCoeff.{u} H J hc
  have hb := (controlled_prod ZCoeff G hH hJ).of_retract (repRetract ZCoeff G hir)
  exact hb.of_retract (baseIso ZCoeff G).symm.retract

end Parafree.Bounds
