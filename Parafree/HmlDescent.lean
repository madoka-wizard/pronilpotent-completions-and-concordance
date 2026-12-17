module

public import Parafree.ProCovers
public import Parafree.Controlled
import Lean.Elab.Tactic.Omega

/-!
# Dimension descent without any rank condition on the subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open CategoryTheory Relative Bounds
open scoped MonoidAlgebra

universe u

variable {α G : Type u} [Group G] {K H : Subgroup G} (k : Type u) [CommRing k]

/-- The projective part of the free-kernel argument uses no fixed-point condition. -/
theorem permutation_pd [IsFreeGroup K] (s : Step K H) :
    HasProjectiveDimensionLT (asRep k G (Perm k H)) 3 := by
  let _ := projective_ideal k K
  let _ := projective_rep k G (ideal k K)
  let _ := projective_rep k G (ideal k K × k[G])
  let _ := projective_rep k G k[G]
  have hs := shortExact k G (s.exact k) (s.relation_injective k) (s.present_surjective k)
  have hd : HasProjectiveDimensionLT (asRep k G (ideal k H)) 2 :=
    (hs.hasProjectiveDimensionLT_X₃_iff 0
      (show Projective (asRep k G (ideal k K × k[G])) from inferInstance)).mpr
      (show HasProjectiveDimensionLT (asRep k G (ideal k K)) 1 from inferInstance)
  let I := ideal k H
  have he : Function.Exact I.subtype I.mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
  have ht := shortExact k G he I.injective_subtype I.mkQ_surjective
  exact (ht.hasProjectiveDimensionLT_X₃_iff 1
    (show Projective (asRep k G k[G]) from inferInstance)).mpr hd

theorem cover_pd {p : ℕ} (h : HasFreeKernelCover G p) :
    ∃ (H : Subgroup G) (a : ℕ), H.index = p ^ a ∧
      HasProjectiveDimensionLT (asRep k G (Perm k H)) 3 := by
  obtain ⟨H,_,⟨a,ha⟩,χ,hχ,hf⟩ := h
  let _ : IsFreeGroup (Splitting.ambientKernel χ) :=
    IsFreeGroup.ofMulEquiv (Splitting.ambientEquiv χ)
  exact ⟨H,a,ha,permutation_pd k (Splitting.choose hχ).step⟩

theorem pd_of_covers (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3) :
    HasProjectiveDimensionLT (Rep.trivial k G k) 3 := by
  obtain ⟨H,a,ha,hH⟩ := cover_pd k h₂
  obtain ⟨J,b,hb,hJ⟩ := cover_pd k h₃
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a (by decide))
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b (by decide))
  have hc : Nat.Coprime H.index J.index := by
    rw [ha,hb]
    exact ((show Nat.Coprime 2 3 from by decide).pow_left a).pow_right b
  obtain ⟨i,r,hir⟩ := split_coprime k H J hc
  have hp : HasProjectiveDimensionLT (asRep k G (Perm k H × Perm k J)) 3 :=
    (sumShortExact k G (Perm k H) (Perm k J)).hasProjectiveDimensionLT_X₂ 3 hH hJ
  have hb' := (repRetract k G hir).hasProjectiveDimensionLT 3
  exact (baseIso k G).symm.retract.hasProjectiveDimensionLT 3

/-- This assertion only requires finite generation of the *subgroup*. -/
theorem local_pd [Group.FG G] {e : G →* P α} (he : Function.Injective e) :
    HasProjectiveDimensionLT (Rep.trivial k G k) 3 := by
  rcases subsingleton_or_nontrivial G with hs|hn
  · have : Projective (Rep.trivial k G k) := inferInstance
    exact hasProjectiveDimensionLT_of_ge _ 1 _ (by decide)
  exact pd_of_covers k (local_cover he Nat.prime_two) (local_cover he Nat.prime_three)

end Parafree.Pro.Homology
