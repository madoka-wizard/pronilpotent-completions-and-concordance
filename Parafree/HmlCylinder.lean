module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Lean.Elab.Tactic.Omega

/-!
# A chain mapping cylinder and its deformation retraction
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

abbrev Chains := ChainComplex (ModuleCat.{0} ℤ) ℕ

variable (A : Chains)

abbrev cap := homotopyCofiber (𝟙 A)
abbrev baseIn := homotopyCofiber.inr (𝟙 A)

theorem base_mono : Mono (baseIn A) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  exact mono_of_mono_fac (inrX_sndX (𝟙 A) i)

def null : cap A ⟶ cap A :=
  Homotopy.nullHomotopicMap' fun i j h =>
    sndX (𝟙 A) i ≫ inlX (𝟙 A) i j h

set_option backward.isDefEq.respectTransparency false in
theorem null_id : null A = 𝟙 (cap A) := by
  ext i : 1
  have hr : (ComplexShape.down ℕ).Rel (i+1) i := rfl
  by_cases h : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
  · apply homotopyCofiber.ext_from_X (𝟙 A) _ i h
    · simp [null,Homotopy.nullHomotopicMap'_f hr h,inlX_d _ _ _ _ hr h,d_sndX_assoc _ _ _ h,Preadditive.add_comp,Preadditive.comp_add]
    · simp [null,Homotopy.nullHomotopicMap'_f hr h,inlX_d _ _ _ _ hr h,
        Preadditive.comp_add]
  · have hh : ∀ j, ¬ (ComplexShape.down ℕ).Rel i j := by
      intro j hj
      exact h (by rw [(ComplexShape.down ℕ).next_eq' hj]; exact hj)
    apply homotopyCofiber.ext_from_X' (𝟙 A) i h
    simp [null,Homotopy.nullHomotopicMap'_f_of_not_rel_left hr hh,inlX_d' _ _ _ hr h]

def cap_contractible : Homotopy (𝟙 (cap A)) 0 := by
  rw [← null_id]
  exact Homotopy.nullHomotopy' _

theorem cap_zero (n : ℕ) : IsZero ((cap A).homology n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← homologyMap_id,(cap_contractible A).homologyMap_eq,homologyMap_zero]

variable {A} {B : Chains} (φ : A ⟶ B)

abbrev total (A B : Chains) := B ⊞ cap A
abbrev graph : A ⟶ total A B := biprod.lift φ (baseIn A)
abbrev projection (A B : Chains) : total A B ⟶ B := biprod.fst
abbrev sectionB (A B : Chains) : B ⟶ total A B := biprod.inl

theorem graph_mono : Mono (graph φ) := by
  have := base_mono A
  exact mono_of_mono_fac (biprod.lift_snd φ (baseIn A))

theorem graph_proj : graph φ ≫ projection A B = φ :=
  biprod.lift_fst _ _

def deformation (A B : Chains) (n : ℕ) : (total A B).homology n ≅ B.homology n where
  hom := homologyMap (projection A B) n
  inv := homologyMap (sectionB A B) n
  hom_inv_id := by
    let l : total A B ⟶ cap A := biprod.snd
    let r : cap A ⟶ total A B := biprod.inr
    have hz : homologyMap (l ≫ r) n = 0 := by
      rw [homologyMap_comp,(cap_zero A n).eq_of_src (homologyMap r n) 0,comp_zero]
    have ht : projection A B ≫ sectionB A B + l ≫ r = 𝟙 (total A B) := biprod.total
    rw [← homologyMap_comp,← homologyMap_id,← ht]
    change _ = (HomologicalComplex.homologyFunctor _ _ n).map _
    rw [Functor.map_add]
    change _ = homologyMap (projection A B ≫ sectionB A B) n + homologyMap (l ≫ r) n
    rw [hz,add_zero]
  inv_hom_id := by
    rw [← homologyMap_comp,sectionB,projection,biprod.inl_fst,homologyMap_id]

end Parafree.Pro.Homology.Orr
