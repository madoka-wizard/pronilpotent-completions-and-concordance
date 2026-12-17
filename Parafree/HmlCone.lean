module

public import Parafree.HmlBarMap
public import Parafree.HmlGeneration
public import Parafree.HmlCoboundary
import Lean.Elab.Tactic.Omega

/-!
# The reduced bar cone of the free group and its pronilpotent completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem free_vanish (F : Type) [Group F] [IsFreeGroup F] (n : ℕ) (hn : 2 ≤ n) :
    IsZero ((bar F).homology n) := by
  let _ := Relative.projective_ideal ℤ (⊤ : Subgroup F)
  let _ := Bounds.projective_rep ℤ F (Relative.ideal ℤ (⊤ : Subgroup F))
  let _ := Bounds.projective_rep ℤ F (MonoidAlgebra ℤ F)
  have he := Bounds.shortExact ℤ F (Relative.exact_trivial (G := F) ℤ)
    (Relative.ideal ℤ (⊤ : Subgroup F)).injective_subtype (Relative.toBase_surjective _ _)
  have hh : Bounds.Vanishes (Bounds.asRep ℤ F (Relative.Base ℤ F)) 2 :=
    Bounds.right he (Bounds.projective (Bounds.asRep ℤ F (Relative.ideal ℤ (⊤ : Subgroup F))))
      (fun i hi => Bounds.projective (Bounds.asRep ℤ F (MonoidAlgebra ℤ F)) i (by omega))
  exact Bounds.retract (Bounds.baseIso ℤ F).symm.retract n (hh n hn)

variable {α G : Type} [Group G] {j : FreeGroup α →* G} {e : G →* P α}

theorem relative (hj : Acyclic.Full j) (hi : Function.Injective e)
    (he : ∀ a, e (j a) = unit (FreeGroup α) a) :
    Nonempty (Surface.second ℤ G ≅ (cone (barMap j)).homology 2) ∧
      ∀ n : ℕ, n ≠ 2 → IsZero ((cone (barMap j)).homology n) := by
  have h₀ : IsIso (homologyMap (barMap j) 0) := h_zero j
  have h₁ : IsIso (homologyMap (barMap j) 1) := h_one j hj e he
  exact ⟨⟨cone_iso (barMap j) (free_vanish _ 2 le_rfl) inferInstance⟩,
    off_second _ (free_vanish _) (vanishes hi (trivial G)) h₀ h₁⟩

abbrev K (α : Type) := cone (barMap (unit (FreeGroup α)))

theorem reduced_homology (α : Type) [Finite α] :
    Subgroup.normalClosure (Set.range (unit (FreeGroup α))) = ⊤ ∧
    Nonempty (Surface.second ℤ (P α) ≅ (K α).homology 2) ∧
    ∀ n : ℕ, n ≠ 2 → IsZero ((K α).homology n) :=
  ⟨normal_generation _,relative (full_unit _) (e := MonoidHom.id _) Function.injective_id
    (fun _ => rfl)⟩

theorem smaller_cone [Finite α] [Group.FG G] (hj : Acyclic.Full j) (hi : Function.Injective e)
    (he : ∀ a, e (j a) = unit (FreeGroup α) a) (n : ℕ) :
    IsZero ((cone (barMap j)).homology n) := by
  obtain ⟨⟨i⟩,hn⟩ := relative hj hi he
  by_cases hn' : n = 2
  · subst n
    exact (ModuleCat.isZero_iff_subsingleton.mpr
      (Central.parafree_zero (hj.parafree hi he))).of_iso i.symm
  exact hn n hn'

end Parafree.Pro.Homology.Orr
