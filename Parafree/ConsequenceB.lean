module

public import Parafree.DimensionOne
public import Parafree.ConsequenceA

/-!
# Consequence B and the unrestricted free cases of A and B
-/

@[expose] public section

namespace Parafree

open CategoryTheory

universe u

variable {G : Type u} [Group G] {r : ℕ}

theorem IsParafree.cd_of_two_covers [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3)
    (ht : AffineAlmostStability.{u,u} G 2) : IntegralCohomologicalDimensionFormula G := by
  refine ⟨fun hs => @Bounds.dimension_zero G _ hs, fun _ _ => Bounds.dimension_one, ?_⟩
  intro hn
  have hd := h.cd_le_two_of_covers h₂ h₃
  have hl : ¬ HasProjectiveDimensionLT (Bounds.trivial G) 2 := fun hle =>
    hn (Bounds.free_of_dimension_at_most_one (noFiniteSubgroups_of_covers h₂ h₃) ht hle)
  have he := le_antisymm hd ((projectiveDimension_ge_iff _ 2).mpr hl)
  simpa using he

theorem dimension_subsingleton (G : Type u) [Group G] [Subsingleton G] :
    IntegralCohomologicalDimensionFormula G := by
  let _ : Unique G := ⟨⟨1⟩,fun _ => Subsingleton.elim _ _⟩
  have hf : IsFreeGroup G := IsFreeGroup.ofMulEquiv
    (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
  exact ⟨fun _ => Bounds.dimension_zero, fun _ _ => Bounds.dimension_one, fun h => (h hf).elim⟩

theorem dimension_free (G : Type u) [Group G] [IsFreeGroup G] :
    IntegralCohomologicalDimensionFormula G :=
  ⟨fun _ => Bounds.dimension_zero, fun _ _ => Bounds.dimension_one,
    fun h => (h inferInstance).elim⟩

theorem homology_free (G : Type u) [Group G] [IsFreeGroup G] :
    IntegralHomologyVanishes G := by
  let k := Relative.ZCoeff.{u}
  let _ := Relative.projective_ideal k (⊤ : Subgroup G)
  let _ := Bounds.projective_rep k G (Relative.I G)
  let _ := Bounds.projective_rep k G (MonoidAlgebra k G)
  have he := Bounds.shortExact k G (Relative.exact_trivial (G := G) k)
    (Relative.I G).injective_subtype (Relative.toBase_surjective _ _)
  have hh : Bounds.Vanishes (Bounds.asRep k G (Relative.Base k G)) 2 :=
    Bounds.right he (Bounds.projective (Bounds.asRep k G (Relative.I G)))
      (fun n hn => Bounds.projective (Bounds.asRep k G (MonoidAlgebra k G)) n (by omega))
  intro n hn
  exact Bounds.retract (Bounds.baseIso k G).symm.retract n (hh n hn)

theorem FreeKernelCoverTheorem.consequenceB (hc : FreeKernelCoverTheorem.{u})
    [Group.FG G] (h : IsParafree G r) (ht : AffineAlmostStability.{u,u} G 2) :
    IntegralCohomologicalDimensionFormula G := by
  rcases subsingleton_or_nontrivial G with hs | hs
  · exact dimension_subsingleton G
  · exact h.cd_of_two_covers (hc G r 2 h Nat.prime_two)
      (hc G r 3 h Nat.prime_three) ht

end Parafree
