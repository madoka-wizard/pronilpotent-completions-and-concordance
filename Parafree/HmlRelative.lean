module

public import Parafree.HmlCylinder
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Lean.Elab.Tactic.Omega

/-!
# Relative homology via the chain mapping cone
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

variable {A B : Chains} (φ : A ⟶ B)

/-- The reduced mapping cone in the quotient model
(B ⊕ Cone(id_A)) / {(φ(a),a)}. -/
abbrev cone := cokernel (graph φ)

abbrev cyl : ShortComplex Chains :=
  ShortComplex.mk (graph φ) (cokernel.π (graph φ)) (cokernel.condition _)

theorem cyl_exact : (cyl φ).ShortExact := by
  let _ := graph_mono φ
  exact {exact := ShortComplex.exact_cokernel (graph φ)}

theorem mono_graph (n : ℕ) (h : Mono (homologyMap φ n)) :
    Mono (homologyMap (graph φ) n) :=
  mono_of_mono_fac (show homologyMap (graph φ) n ≫ (deformation A B n).hom =
    homologyMap φ n from by
      change _ ≫ homologyMap (projection A B) n = _
      rw [← homologyMap_comp,graph_proj])

theorem epi_graph (n : ℕ) (h : Epi (homologyMap φ n)) :
    Epi (homologyMap (graph φ) n) := by
  have he : homologyMap (graph φ) n ≫ (deformation A B n).hom = homologyMap φ n := by
    change _ ≫ homologyMap (projection A B) n = _
    rw [← homologyMap_comp,graph_proj]
  rw [(deformation A B n).eq_comp_inv.mpr he]
  infer_instance

theorem cone_zero (n : ℕ) (h : Epi (homologyMap φ n))
    (h' : ∀ i, (ComplexShape.down ℕ).Rel n i → Mono (homologyMap φ i)) :
    IsZero ((cone φ).homology n) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
    ((cyl_exact φ).exactAt_X₃ n (epi_graph φ n h) (fun i hi => mono_graph φ i (h' i hi)))

theorem cone_iso_aux (h : IsZero (A.homology 2)) (h' : Mono (homologyMap φ 1)) :
    IsIso (homologyMap (cyl φ).g 2) := by
  have hs := cyl_exact φ
  have hm : Mono (homologyMap (cyl φ).g 2) :=
    (hs.homology_exact₂ 2).mono_g_iff.mpr (h.eq_of_src _ _)
  have he : Epi (homologyMap (cyl φ).g 2) :=
    (hs.homology_exact₃ 2 1 rfl).epi_f_iff.mpr
      ((hs.homology_exact₁ 2 1 rfl).mono_g_iff.mp (mono_graph φ _ h'))
  exact isIso_of_mono_of_epi _

def cone_iso (h : IsZero (A.homology 2)) (h' : Mono (homologyMap φ 1)) :
    B.homology 2 ≅ (cone φ).homology 2 :=
  let _ := cone_iso_aux φ h h'
  (deformation A B 2).symm ≪≫ asIso (homologyMap (cyl φ).g 2)

theorem off_second (h : ∀ n : ℕ, 2 ≤ n → IsZero (A.homology n))
    (k : ∀ n : ℕ, 3 ≤ n → IsZero (B.homology n))
    (h₀ : IsIso (homologyMap φ 0)) (h₁ : IsIso (homologyMap φ 1))
    (n : ℕ) (hn : n ≠ 2) : IsZero ((cone φ).homology n) := by
  apply cone_zero
  · rcases n with _|(_|n)
    · infer_instance
    · infer_instance
    exact (k _ (by omega)).epi _
  · intro i hi
    change i+1 = n at hi
    subst n
    rcases i with _|(_|i)
    · infer_instance
    · contradiction
    exact (h _ (by omega)).mono _

end Parafree.Pro.Homology.Orr
