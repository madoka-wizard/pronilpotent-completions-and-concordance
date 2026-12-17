module

public import Parafree.HmlTransfer
public import Parafree.HmlFiniteComparison
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous coordinates for homology, conjugation, inclusion and transfer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory Finsupp Cover Family Surface
open scoped MonoidAlgebra

variable {G : Type} [Group G]

structure Model (R : Type) [CommRing R] (U : Subgroup G) [U.Normal] [Finite (G ⧸ U)] where
  up : (Bits →₀ R[G ⧸ U]) ≃ₗ[R] second R U
  down : (Bits →₀ R) ≃ₗ[R] second R G
  act (q : G ⧸ U) (x : Bits →₀ R[G ⧸ U]) :
    action R U q (up x) = up (push (right R q) x)
  inc (x : Bits →₀ R[G ⧸ U]) :
    inclusion R U (up x) = down (push (aug R _) x)
  tr (x : Bits →₀ R) :
    let _ := Fintype.ofFinite (G ⧸ U)
    transfer R U (down x) = up (push (Cosets.norm R _) x)

variable {α : Type} [Finite α] [Nontrivial α]
    (U : Subgroup (P α)) [U.Normal] [Finite (P α ⧸ U)]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p (P α ⧸ U))

include hp in
theorem has_model (e : ℕ) (he : 1 ≤ e) : Nonempty (Model (ZMod (p^e)) U) := by
  let R := ZMod (p^e)
  let Q := P α ⧸ U
  let _ := Fintype.ofFinite Q
  let _ := homology_additive R (P α) 2
  let T := Cover.functor (projQ U) R 2
  obtain ⟨z,hz⟩ := finite_comparison hp (projQ U) e he
  have hS : Finite (Cover.regular R Q) := Finite.of_injective (fun a : R[Q] => (a.coeff : Q → R))
    (fun _ _ h => MonoidAlgebra.coeff_inj.mp (DFunLike.coe_injective h))
  let C := fun M : Rep.{0} R Q => (compare T z (M := M)).toZModLinearMap (p^e)
  let H := LinearEquiv.ofBijective (C (Cover.regular R Q)) (hz _ hS)
  let B := LinearEquiv.ofBijective (C (Surface.trivial R Q)) (hz _ (inferInstanceAs (Finite R)))
  let J : (Bits →₀ R[Q]) ≃ₗ[R] second R U := H.trans (shapiro U R).symm
  have hJ (x : Bits →₀ R[Q]) : shapiro U R (J x) = H x :=
    (shapiro U R).apply_symm_apply _
  refine ⟨⟨J,B,?_,?_,?_⟩⟩
  · intro q x
    apply (shapiro U R).injective
    exact (action_apply R U q (J x)).trans
      ((congrArg (fun y => T.map (right R q) y) (hJ x)).trans
        ((commute T z (right R q) x).trans (hJ _).symm))
  · intro x
    exact (inclusion_apply R U (J x)).trans
      ((congrArg (fun y => T.map (aug R Q) y) (hJ x)).trans (commute T z (aug R Q) x))
  · intro x
    apply (shapiro U R).injective
    exact (transfer_apply R U (B x)).trans
      ((commute T z (Cosets.norm R Q) x).trans (hJ _).symm)

end Parafree.Pro.Homology.Cosets
