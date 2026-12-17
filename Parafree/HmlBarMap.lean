module

public import Parafree.HmlRelative
public import Parafree.HmlDense
public import Parafree.HmlCrossed
public import Parafree.HmlSurface
import Lean.Elab.Tactic.Omega

/-!
# The canonical maps in degrees zero and one
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits groupHomology Finsupp
open scoped TensorProduct

variable {F G : Type} [Group F] [Group G]

abbrev trivial (F : Type) [Group F] := Surface.trivial ℤ F
abbrev bar (F : Type) [Group F] := inhomogeneousChains (trivial F)
abbrev barMap (j : F →* G) : bar F ⟶ bar G :=
  chainsMap (B := trivial G) j (𝟙 (trivial F))
abbrev inducedH (j : F →* G) (n : ℕ) :=
  groupHomology.map (B := trivial G) j (𝟙 (trivial F)) n

theorem h_zero (j : F →* G) : IsIso (inducedH j 0) := by
  have he {A B : Type} [Group A] [Group B] (f : A →* B) :
      H0π (trivial A) ≫ inducedH f 0 = H0π (trivial B) := by
    erw [inducedH,H0π_comp_map]
    exact Category.id_comp _
  refine ⟨inducedH (1 : G →* F) 0,?_,?_⟩
  · rw [← cancel_epi (H0π (trivial F)),← assoc,he,he,comp_id]
  · rw [← cancel_epi (H0π (trivial G)),← assoc,he,he,comp_id]

def first (G : Type) [Group G] : H1 (trivial G) ≃+ Ab G :=
  (H1AddEquivOfIsTrivial _).trans (TensorProduct.rid ℤ (Ab G)).toAddEquiv

abbrev letter (g : G) : H1 (trivial G) :=
  H1π (trivial G) ((cycles₁IsoOfIsTrivial (trivial G)).inv (single g 1))

theorem first_letter (g : G) : first G (letter g) = ab g := by
  rw [first,letter,AddEquiv.trans_apply,H1AddEquivOfIsTrivial_single]
  change (TensorProduct.rid ℤ (Ab G)) (ab g ⊗ₜ[ℤ] (1 : ℤ)) = ab g
  rw [TensorProduct.rid_tmul,one_smul]

theorem letter_surj (G : Type) [Group G] : Function.Surjective (letter (G := G)) := by
  intro x
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (commutator G) ((first G x).toMul)
  exact ⟨g,(first G).injective ((first_letter g).trans (congrArg Additive.ofMul hg))⟩

theorem letter_map (j : F →* G) (x : F) : inducedH j 1 (letter x) = letter (j x) := by
  erw [letter,inducedH,H1π_comp_map_apply,letter]
  apply congrArg (H1π (trivial G))
  apply Subtype.ext
  erw [coe_mapCycles₁,cycles₁IsoOfIsTrivial_inv_apply,cycles₁IsoOfIsTrivial_inv_apply]
  simp [chainsMap₁]
  rfl

theorem h_one (j : F →* G) (hj : Acyclic.Full j) (e : G →* Completion F)
    (he : ∀ a, e (j a) = unit F a) : IsIso (inducedH j 1) := by
  obtain ⟨u,_,hu⟩ := extend_nil (Abelianization.of : F →* Abelianization F)
  let t := Abelianization.lift (u.comp e)
  have hl (a : F) : t (Abelianization.of (j a)) = Abelianization.of a := by
    rw [show t = Abelianization.lift (u.comp e) from rfl,Abelianization.lift_apply_of,
      MonoidHom.comp_apply,he,hu]
  have hm : Mono (inducedH j 1) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    obtain ⟨a,rfl⟩ := letter_surj F x
    obtain ⟨b,rfl⟩ := letter_surj F y
    rw [letter_map,letter_map] at h
    have hh := congrArg (first G) h
    rw [first_letter,first_letter] at hh
    apply (first F).injective
    rw [first_letter,first_letter]
    exact congrArg Additive.ofMul ((hl a).symm.trans
      ((congrArg t (congrArg Additive.toMul hh)).trans (hl b)))
  have hepi : Epi (inducedH j 1) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨b,rfl⟩ := letter_surj G x
    obtain ⟨a,ha⟩ := hj b
    refine ⟨letter a,?_⟩
    rw [letter_map]
    apply (first G).injective
    rw [first_letter,first_letter]
    exact congrArg Additive.ofMul ha
  exact isIso_of_mono_of_epi _

theorem full_unit (F : Type) [Group F] [Group.FG F] : Acyclic.Full (unit F) := by
  obtain ⟨u,_,hu⟩ := extend_nil (Abelianization.of : F →* Abelianization F)
  let k := (Abelianization.map (unit F)).comp u
  have h : k = Abelianization.of := Cover.by_generators k _ (by
    apply MonoidHom.ext
    intro a
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,
      MonoidHom.comp_apply,hu,
      Abelianization.map_of])
  intro x
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (commutator F) (u x)
  exact ⟨a,(Abelianization.map_of (unit F) a).symm.trans
    ((congrArg (Abelianization.map (unit F)) ha).trans (DFunLike.congr_fun h x))⟩

end Parafree.Pro.Homology.Orr
