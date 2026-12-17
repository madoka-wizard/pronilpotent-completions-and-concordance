module

public import Parafree.AugmentationAction
public import Mathlib.Algebra.Module.Projective

/-!
# The dimension-one implication using affine almost stability at p = 2
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u

open scoped MonoidAlgebra
open MulAction

variable {G : Type u} [Group G]

def diffTop (g : G) : I G := delta ZCoeff ⊤ ⟨g, Subgroup.mem_top g⟩

theorem diffTop_mul (g h : G) :
    diffTop (g * h) = diffTop g + unitVec ZCoeff g • diffTop h :=
  Subtype.ext (difference_mul _ _ _)

theorem reduceFree_smul (g : G) (v : I G →₀ (ZCoeff.{u})[G]) :
    reduceFree (unitVec ZCoeff g • v) = regular G 2 g • reduceFree v := by
  apply Finsupp.ext
  intro i
  change reduction G (unitVec ZCoeff g * v i) = regular G 2 g * reduction G (v i)
  rw [map_mul, reduction_vec]

theorem affine_of_projective [Module.Projective (ZCoeff.{u})[G] (I G)] :
    ∃ c : FreeCocycle G 2 (I G),
      ∀ g, evaluate (c.val g) = regular G 2 g - 1 := by
  obtain ⟨σ,hσ⟩ := (Module.projective_def (R := (ZCoeff.{u})[G]) (P := I G)).mp inferInstance
  refine ⟨⟨fun g => reduceFree (σ (diffTop g)), ?_⟩, ?_⟩
  · intro g h
    rw [diffTop_mul, map_add, map_add, map_smul, reduceFree_smul]
  · intro g
    change evaluate (reduceFree (σ (diffTop g))) = _
    rw [eval_reduction, hσ (diffTop g)]
    change reduction G (unitVec ZCoeff g - 1) = _
    rw [map_sub, reduction_vec, map_one]

theorem finite_vertex {c : FreeCocycle G 2 (I G)}
    (he : ∀ g, evaluate (c.val g) = regular G 2 g - 1)
    (v : c.Vertex) : Finite (stabilizer G v) := by
  apply finite_stabilizer_of_sum (evaluate v.coord + 1)
    (by rw [map_add, eval_aug, map_one, zero_add])
  intro g hg
  have hh : regular G 2 g • v.coord + c.val g = v.coord :=
    congrArg FreeCocycle.Vertex.coord (mem_stabilizer_iff.mp hg)
  have heq := congrArg evaluate hh
  rw [map_add, map_smul, he, smul_eq_mul, ← add_sub_assoc, sub_eq_iff_eq_add] at heq
  rw [mul_add, mul_one]
  exact heq

theorem free_of_projective_ideal (hf : NoFiniteSubgroups G)
    (ht : AffineAlmostStability.{u,u} G 2) [Module.Projective (ZCoeff.{u})[G] (I G)] :
    IsFreeGroup G := by
  obtain ⟨c,he⟩ := affine_of_projective (G := G)
  obtain ⟨T, act, hc, hE⟩ := ht _ c
  apply T.isFreeGroup hc _ (fun e => hf _ (hE e))
  intro v
  rw [hf (stabilizer G v) (finite_vertex he v)]
  exact IsFreeGroup.ofMulEquiv
    (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* (⊥ : Subgroup G))

end Parafree.Relative
