module

public import Parafree.HmlTilesVertices
public import Parafree.HmlTilesEuler
public import Parafree.HmlFibreStages
public import Parafree.HmlFibreSecond
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The orbit counts in dimensions zero, one and two
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Fibre

attribute [local instance] action onV₃ onE₃ onV₅ onE₅

theorem index_ne_zero : G.index ≠ 0 := by rw [actual_index];decide

theorem vertices_count : Nat.card (O G (Vert 3 × Vert 5)) = 280 := by
  rw [pair_count (vertices 3) (vertices 5) G (fun _ _ => rfl) (fun _ _ => rfl)
    free_vertices index_ne_zero]
  simp only [actual_index,stabilizer_size]
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_option,mult]

theorem horizontal_count : Nat.card (O G (Edge 3 × Vert 5)) = 336 := by
  rw [pair_count (edgeReps 3) (vertices 5) G (fun _ _ => rfl) (fun _ _ => rfl)
    free_h index_ne_zero]
  simp only [actual_index,edge_stab_size,stabilizer_size]
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_option,mult]

theorem vertical_count : Nat.card (O G (Vert 3 × Edge 5)) = 400 := by
  rw [pair_count (vertices 3) (edgeReps 5) G (fun _ _ => rfl) (fun _ _ => rfl)
    free_v index_ne_zero]
  simp only [actual_index,stabilizer_size,edge_stab_size]
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_option,mult]

theorem squares_count : Nat.card (O G (Square (T 3) (T 5))) = 480 := by
  rw [pair_count (edgeReps 3) (edgeReps 5) G (fun _ _ => rfl) (fun _ _ => rfl)
    free_squares index_ne_zero]
  simp only [actual_index,edge_stab_size]
  rw [Fintype.sum_prod_type]
  simp

theorem lines_count : Nat.card (O G (Line (T 3) (T 5))) = 736 := by
  let _ := Nat.finite_of_card_ne_zero (show Nat.card (O G (Edge 3 × Vert 5)) ≠ 0 by
    rw [horizontal_count];decide)
  let _ := Nat.finite_of_card_ne_zero (show Nat.card (O G (Vert 3 × Edge 5)) ≠ 0 by
    rw [vertical_count];decide)
  exact (orbits_sum G (Edge 3 × Vert 5) (Vert 3 × Edge 5)).trans
    (congrArg₂ Nat.add horizontal_count vertical_count)

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## The second integral homology of the fibre product is free of rank 23
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Fibre

attribute [local instance] action onV₃ onE₃ onV₅ onE₅

open Module

theorem computed :
    Module.Free ℤ (Surface.second ℤ G) ∧ Module.Finite ℤ (Surface.second ℤ G) ∧
    finrank ℤ (Surface.second ℤ G) = 23 := by
  let _ := Nat.finite_of_card_ne_zero (show Nat.card (O G (Vert 3 × Vert 5)) ≠ 0 by
    rw [vertices_count];decide)
  let _ := Nat.finite_of_card_ne_zero (show Nat.card (O G (Line (T 3) (T 5))) ≠ 0 by
    rw [lines_count];decide)
  let _ := Nat.finite_of_card_ne_zero (show Nat.card (O G (Square (T 3) (T 5))) ≠ 0 by
    rw [squares_count];decide)
  let _ := G_h1_finite
  refine ⟨integral_free _ _ compatible₃ compatible₅ free_vertices free_lines,
    integral_finite _ _ compatible₃ compatible₅ free_vertices free_lines,?_⟩
  have he := euler _ _ compatible₃ compatible₅ free_vertices free_lines
  rw [vertices_count,lines_count,squares_count] at he
  exact Nat.add_right_cancel (Nat.add_right_cancel (show
    finrank ℤ (Surface.second ℤ G) + 736 + 1 = 23 + 736 + 1 from he))

def iso : Surface.second ℤ G ≃ₗ[ℤ] (Fin 23 → ℤ) := by
  obtain ⟨hf,hn,hr⟩ := computed
  exact ((Module.finBasis ℤ (Surface.second ℤ G)).reindex (finCongr hr)).equivFun

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## Remark 7.2 and the failure of Theorem D for residual nilpotence alone
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Classifying

theorem G_h2_nonzero : ¬ Subsingleton (Surface.second ℤ G) := by
  intro h
  have he : (0 : Fin 23 → ℤ) = 1 :=
    Tiles.iso.symm.injective (Subsingleton.elim _ _)
  exact zero_ne_one (congrFun he 0 : (0:ℤ) = 1)

/-- The epimorphisms and the subgroup are the concrete ones from Remark 7.2.
The isomorphisms on the quotients all come from the same inclusion. -/
theorem remark72 :
    Function.Surjective α3 ∧ Function.Surjective α5 ∧ G.index = 120 ∧
    Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
    residual G = ⊥ ∧ residual H = ⊥ ∧ NoTorsion G ∧
    Orr.Stages G.subtype ∧
    Finite (Abelianization G) ∧ Finite (Abelianization H) ∧
    Nonempty (Surface.second ℤ G ≃ₗ[ℤ] (Fin 23 → ℤ)) ∧
    Subsingleton (Surface.second ℤ H) ∧ ¬ Nil.RTFN G ∧ ¬ Nil.RTFN H :=
  ⟨left_onto,right_onto,actual_index,G_fp,H_fp,G_residual,H_residual,G_tf,on_quotients,
    G_ab_finite,H_ab_finite,⟨Tiles.iso⟩,H_h2,G_not_RTFN,H_not_RTFN⟩

theorem counterexample :
    ∃ (B C : Type) (_ : Group B) (_ : Group C),
      Group.IsFinitelyPresented B ∧ Group.IsFinitelyPresented C ∧
      residual B = ⊥ ∧ residual C = ⊥ ∧ NoTorsion B ∧ Genus.Same B C ∧
      ¬ (Subsingleton (Surface.second ℤ B) ↔ Subsingleton (Surface.second ℤ C)) :=
  ⟨G,H,inferInstance,inferInstance,G_fp,H_fp,G_residual,H_residual,G_tf,same,
    fun h => G_h2_nonzero (h.mpr H_h2)⟩

end Parafree.Pro.Homology.Revised.Fibre

end
