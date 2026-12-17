module

public import Parafree.AbelianRank
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The rational first Betti number and the rank formula

We use the abelianization model of first homology. The proof uses the
classification of finitely generated abelian groups and actual base
change to the rationals.
-/

@[expose] public section

namespace Parafree

open TensorProduct

universe u v w

variable {G : Type u} [Group G] {p a r : ℕ}

noncomputable def bettiOne (G : Type u) [Group G] :=
  Module.finrank ℚ (ℚ ⊗[ℤ] Ab G)

theorem rational_tmul_torsion {M : Type v} [AddCommGroup M]
    (q : ℚ) (x : M) (hx : IsOfFinAddOrder x) : q ⊗ₜ[ℤ] x = 0 := by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have he : n • (q / (n : ℚ)) = q := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [← he, smul_tmul, hnx, tmul_zero]

noncomputable def rationalDropFinite (M : Type v) [AddCommGroup M]
    (T : Type w) [AddCommGroup T] [Finite T] :
    (ℚ ⊗[ℤ] (M × T)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] M) := by
  let f := (LinearMap.fst ℤ M T).baseChange ℚ
  let g := (LinearMap.inl ℤ M T).baseChange ℚ
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q m => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | tmul q x =>
      obtain ⟨m, t⟩ := x
      have ht : IsOfFinAddOrder ((0 : M), t) := by
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨addOrderOf t, addOrderOf_pos _, ?_⟩
        rw [Prod.smul_mk, smul_zero, addOrderOf_nsmul_eq_zero]
        rfl
      change q ⊗ₜ[ℤ] (m, (0 : T)) = q ⊗ₜ[ℤ] (m, t)
      rw [show (m, t) = (m, (0 : T)) + (0, t) by simp, tmul_add,
        rational_tmul_torsion _ _ ht, add_zero]

theorem bettiOne_of_decomposition {T : Type v} [AddCommGroup T] [Finite T]
    (E : Ab G ≃+ (Fin r → ℤ) × T) : bettiOne G = r := by
  let e := (LinearEquiv.baseChange ℤ ℚ _ _ E.toIntLinearEquiv).trans
    (rationalDropFinite _ _)
  rw [bettiOne, e.finrank_eq, Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin]

theorem CountsPLifts.bettiOne_eq [Group.FG G] (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) : bettiOne G = r := by
  obtain ⟨_, _, _, _, ⟨E⟩⟩ := h.decomposition hp
  exact bettiOne_of_decomposition E

theorem IsParafree.bettiOne_eq [Group.FG G] (h : IsParafree G r) :
    bettiOne G = r := (h.countsPLifts Nat.prime_two).bettiOne_eq Nat.prime_two

/-- Formula (1) for the finite lifting property. -/
theorem CountsPLifts.bettiOne_normal [Group.FG G]
    (h : CountsPLifts.{u,u} G p r) (hp : p.Prime) (hr : 0 < r)
    (U : Subgroup G) [U.Normal] (hi : U.index = p ^ a) :
    bettiOne U = 1 + U.index * (r - 1) := by
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  exact (h.normal hp hr U hi).bettiOne_eq hp

theorem IsParafree.bettiOne_normal [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (U : Subgroup G) [U.Normal] (hi : U.index = p ^ a) :
    bettiOne U = 1 + U.index * (bettiOne G - 1) := by
  rw [h.bettiOne_eq]
  exact (h.countsPLifts hp).bettiOne_normal hp h.rank_pos U hi

theorem IsParafree.no_p_torsion_normal [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (U : Subgroup G) [U.Normal] (hi : U.index = p ^ a) :
    Function.Injective (fun x : Ab U => p • x) := by
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  exact (h.countsPLifts_normal hp U hi).no_p_torsion hp

/-- The second subgroup in the tower need not be normal in G. -/
theorem IsParafree.bettiOne_tower [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (H : Subgroup G) [H.Normal] (hi : H.index = p ^ a)
    {b : ℕ} (U : Subgroup H) [U.Normal] (hu : U.index = p ^ b) :
    bettiOne U = 1 + U.index * (bettiOne H - 1) := by
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  rw [h.bettiOne_normal hp H hi, h.bettiOne_eq]
  exact (h.countsPLifts_normal hp H hi).bettiOne_normal hp
    (Nat.add_pos_left Nat.one_pos _) U hu

end Parafree
