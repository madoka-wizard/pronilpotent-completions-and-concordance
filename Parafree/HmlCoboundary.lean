module

public import Parafree.HmlUniversal
public import Parafree.ParafreeTheorem
import Lean.Elab.Tactic.Omega

/-!
# Closed two-cochains on a free group or a finitely generated parafree group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Central

open Surface Coeff groupHomology Finsupp
open scoped TensorProduct

variable {G D : Type} [Group G] [AddCommGroup D]

/-- Comparison with the universe-lifted integral coefficients used by the earlier project. -/
theorem unlift [Module.Free ℤ (Ab G)] (h : IntegralHomologyVanishes G) :
    Subsingleton (second ℤ G) := by
  let A := second ℤ G
  let d : ULift.{0} ℤ →ₗ[ℤ] ℤ := overZ (AddMonoidHom.mk' ULift.down fun _ _ => rfl)
  let f := TensorProduct.map (LinearMap.id (R := ℤ) (M := A)) d
  have hs : Subsingleton (second (ULift.{0} ℤ) G) :=
    ModuleCat.subsingleton_of_isZero (h 2 le_rfl)
  constructor
  intro a b
  have he : a ⊗ₜ[ℤ] (1 : ULift.{0} ℤ) = b ⊗ₜ[ℤ] (1 : ULift.{0} ℤ) :=
    (Coeff.bijective (ULift.{0} ℤ) G (ULift.{0} ℤ)).1 (Subsingleton.elim _ _)
  have he' := congrArg f he
  unfold f at he'
  rw [TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearMap.id_apply,show d 1 = 1 from rfl] at he'
  exact (TensorProduct.rid ℤ A).symm.injective he'

theorem freeAb (α : Type) : Module.Free ℤ (Ab (FreeGroup α)) := by
  let e : Ab (FreeGroup α) ≃+ (α →₀ ℤ) := FreeAbelianGroup.equivFinsupp α
  exact Module.Free.of_equiv e.symm.toIntLinearEquiv

theorem parafreeAb {r : ℕ} (h : IsParafree G r) : Module.Free ℤ (Ab G) := by
  obtain ⟨e⟩ := h.abelianization
  let b : Ab G ≃+ (Fin r → ℤ) := MulEquiv.toAdditive e
  exact Module.Free.of_equiv b.symm.toIntLinearEquiv

theorem parafree_zero [Group.FG G] {r : ℕ} (h : IsParafree G r) :
    Subsingleton (second ℤ G) := by
  let _ := parafreeAb h
  exact unlift h.homology_vanishes

/-- A cocycle is a coboundary when H₂ vanishes and the abelianization is free. -/
theorem coboundary [Module.Free ℤ (Ab G)] [Subsingleton (second ℤ G)]
    {c : G → G → D} (hc : Closed c) :
    ∃ f : G → D, ∀ x y, c x y = f y - f (x*y) + f x := by
  obtain ⟨t,ht⟩ := partial_inverse G
  let s : Split G := ⟨t,ht⟩
  let u := integrate ℤ c
  refine ⟨fun x => u (t (single x 1)),fun x y => ?_⟩
  let z := s.project (single (x,y) 1)
  have hb : z.val ∈ boundaries₂ (T ℤ G ℤ) := (pi₂_kernel z).mp (Subsingleton.elim _ _)
  have he : u (single (x,y) 1 - t (d₂₁ (T ℤ G ℤ) (single (x,y) 1))) = 0 :=
    kills_boundary ℤ hc hb
  rw [map_sub,sub_eq_zero,d₂₁_single] at he
  change u (single (x,y) 1) = u (t (single y 1 - single (x*y) 1 + single x 1)) at he
  rw [map_add,map_sub,map_add,map_sub] at he
  simpa only [u,integrate,linearCombination_single,one_smul] using he

theorem free_coboundary {α : Type} {c : FreeGroup α → FreeGroup α → D} (hc : Closed c) :
    ∃ f : FreeGroup α → D, ∀ x y, c x y = f y - f (x*y) + f x := by
  let _ := freeAb α
  let _ := unlift (homology_free (FreeGroup α))
  exact coboundary hc

end Parafree.Pro.Homology.Central
