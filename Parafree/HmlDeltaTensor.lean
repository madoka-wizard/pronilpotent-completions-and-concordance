module

public import Parafree.HmlTheoremA
public import Parafree.HmlRelativeBound
public import Parafree.HmlDeltaPropositionEight
public import Parafree.HmlSupport
public import Parafree.HmlDeltaSequence
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A bar resolution for tensor products with ground-projective representations
-/

noncomputable section

namespace Parafree.Adic.Delta

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Pro.Dimension Pro.Homology.Revised groupHomology Rep

variable {k G : Type u} [CommRing k] [Group G]

theorem preserves_homology (A : Rep.{u} k G) (ha : Module.Projective k A) :
    (tensorLeft A).PreservesHomology := by
  have hm : (tensorLeft A).PreservesMonomorphisms := by
    constructor
    intro B C f hf
    exact (Rep.mono_iff_injective _).mpr
      (preserves_inj ha f.hom.toLinearMap ((Rep.mono_iff_injective f).mp hf))
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels (tensorLeft A)

def reassociate (M A : Rep.{u} k G) :
    (coinvariantsTensor k G).obj (M ⊗ A) ≅
      tensorLeft A ⋙ (coinvariantsTensor k G).obj M :=
  Functor.isoWhiskerRight (tensorLeftTensor M A) (coinvariantsFunctor k G)

def torIsoTensor [DecidableEq G] (M A : Rep.{u} k G) (ha : Module.Projective k A) (n : ℕ) :
    groupHomology (M ⊗ A) n ≅ ((Rep.Tor k G n).obj M).obj A := by
  let _ := preserves_projective A ha
  let _ := preserves_homology A ha
  let P := barResolution k G
  let Q := (tensorLeft A).mapProjectiveResolution P
  let e := (NatIso.mapHomologicalComplex (reassociate M A) (ComplexShape.down ℕ)).app P.complex
  exact groupHomologyIso (M ⊗ A) n P ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).mapIso e ≪≫
    (Rep.torIso M Q n).symm ≪≫ ((Rep.Tor k G n).obj M).mapIso (ρ_ A)

theorem tensor_vanish (M A : Rep.{u} k G) (ha : Module.Projective k A)
    (h : HasProjectiveDimensionLT A 2) (n : ℕ) (hn : 2 ≤ n) :
    IsZero (groupHomology (M ⊗ A) n) := by
  classical
  exact (tor_of_one h M n hn).of_iso (torIsoTensor M A ha n)

end Parafree.Adic.Delta

end

/-!
## Vanishing in arbitrary subgroups by finite support
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

open CategoryTheory.MonoidalCategory Pro.Homology

theorem finite_step [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e)
    (M : Rep.{0} ℤ G) (n : ℕ) (hn : 2 ≤ n) :
    IsZero (groupHomology (M ⊗ Rep.res e (D F (Space F))) n) := by
  cases n with
  | zero => omega
  | succ n =>
    apply vanishing_of_fg
    intro H hH
    let _ := (Group.fg_iff_subgroup_fg H).mpr hH
    let L := e.comp H.subtype
    let _ := MulAction.compHom (Space F) L
    let _ := ground_free H (Space F)
    exact tensor_vanish (Rep.res H.subtype M) (D H (Space F))
      inferInstance (pd hp (he.comp H.subtype_injective : Function.Injective L)) (n+1) hn

theorem tor_zero [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e)
    (M : Rep.{0} ℤ G) (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((Rep.Tor ℤ G n).obj M).obj (Rep.res e (D F (Space F)))) := by
  classical
  let _ := MulAction.compHom (Space F) e
  let _ := ground_free G (Space F)
  exact (finite_step hp he M n hn).of_iso (torIsoTensor M (D G (Space F)) inferInstance n).symm

end Parafree.Adic.Delta

end

/-!
## The augmentation sequence with arbitrary coefficients
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

variable {G X I : Type} [Group G] [MulAction G X]

abbrev Perm (X : Type) [MulAction G X] (M : Rep.{0} ℤ G) :=
  Rep.ofMulAction ℤ G X ⊗ M

abbrev augment (X : Type) [MulAction G X] (M : Rep.{0} ℤ G) : Perm X M ⟶ M :=
  (ε G X ▷ M) ≫ (λ_ M).hom

theorem coefficients [Nonempty X] (M : Rep.{0} ℤ G) :
    ((sequence G X).map (tensorRight M)).ShortExact := by
  let _ : Module ℤ M := M.hV2
  have hs := exact_sequence G X
  have hg := (Rep.epi_iff_surjective _).mp hs.epi_g
  refine { exact := (exact_at _).mpr ?_
           mono_f := (Rep.mono_iff_injective _).mpr ?_
           epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · exact rTensor_exact M ((exact_at _).mp hs.exact) hg
  · have hl : (project (Classical.arbitrary X)).comp (kernel X).subtype = LinearMap.id :=
      LinearMap.ext (project_diff _)
    change Function.Injective (((kernel X).subtype.rTensor M) : _ → _)
    apply Function.LeftInverse.injective (g := (project (Classical.arbitrary X)).rTensor M)
    intro x
    rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,hl,LinearMap.rTensor_id,LinearMap.id_apply]
  · exact LinearMap.rTensor_surjective M (g := (sequence G X).g.hom.toLinearMap) hg

theorem augment_mono [Nonempty X] (M : Rep.{0} ℤ G) (n : ℕ)
    (h : IsZero (groupHomology (D G X ⊗ M) n)) :
    Mono ((groupHomology.functor ℤ G n).map (augment X M)) := by
  have hm : Mono ((groupHomology.functor ℤ G n).map (ε G X ▷ M)) :=
    (mapShortComplex₂_exact (coefficients (X := X) M) n).mono_g (h.eq_of_src _ _)
  rw [augment,Functor.map_comp]
  infer_instance

theorem augment_epi [Nonempty X] (M : Rep.{0} ℤ G) (n : ℕ)
    (h : IsZero (groupHomology (D G X ⊗ M) n)) :
    Epi ((groupHomology.functor ℤ G (n+1)).map (augment X M)) := by
  have he : Epi ((groupHomology.functor ℤ G (n+1)).map (ε G X ▷ M)) :=
    (mapShortComplex₃_exact (coefficients (X := X) M) (i := n+1) (j := n) rfl).epi_f
      (h.eq_of_tgt _ _)
  rw [augment,Functor.map_comp]
  infer_instance

end Parafree.Adic.Delta

end

/-!
## The augmentation comparison in degrees two and higher
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

open CategoryTheory.MonoidalCategory

variable [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e)

include hp he

theorem flipped (M : Rep.{0} ℤ G) (n : ℕ) (hn : 2 ≤ n) :
    IsZero (groupHomology (D G (Ambient e) ⊗ M) n) :=
  (finite_step hp he M n hn).of_iso
    ((groupHomology.functor ℤ G n).mapIso (β_ (D G (Ambient e)) M))

theorem reduction (M : Rep.{0} ℤ G) (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective ((groupHomology.functor ℤ G n).map (augment (Ambient e) M)) ∧
    (3 ≤ n → Function.Surjective ((groupHomology.functor ℤ G n).map (augment (Ambient e) M))) := by
  let _ : Nonempty (Ambient e) := ⟨Sum.inr 1⟩
  refine ⟨(ModuleCat.mono_iff_injective _).mp (augment_mono M n (flipped hp he M n hn)),?_⟩
  intro hn'
  cases n with
  | zero => omega
  | succ n =>
    exact (ModuleCat.epi_iff_surjective _).mp (augment_epi M n (flipped hp he M n (by omega)))

end Parafree.Adic.Delta

end
