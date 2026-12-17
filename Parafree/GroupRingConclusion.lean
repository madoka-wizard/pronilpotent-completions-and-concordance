module

public import Parafree.IntegerDimension
public import Parafree.ExplicitABCDE
import Lean.Elab.Tactic.Omega

/-!
# Finitely generated parafree groups, all conclusions with geometric and module formulations
-/

@[expose] public section

namespace Parafree

open CategoryTheory

universe u

variable {G : Type u} [Group G] {r : ℕ}

/-- Even in rank zero one may choose positive matrix size. -/
theorem IntegrallyLinear.positive (h : IntegrallyLinear G) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ, Function.Injective f := by
  rcases subsingleton_or_nontrivial G with h₀|h₁
  · exact ⟨1,by decide,1,fun a b _ => h₀.elim a b⟩
  obtain ⟨N,f,hf⟩ := h
  have hn : N ≠ 0 := by
    intro e
    subst N
    obtain ⟨x,y,hxy⟩ := h₁.exists_pair_ne
    exact hxy (hf (Subsingleton.elim _ _))
  exact ⟨N,Nat.pos_of_ne_zero hn,f,hf⟩

/-- All ranks are allowed. Nontriviality is needed only in the first assertion. -/
theorem IsParafree.full_theorem [Group.FG G] (h : IsParafree G r) :
    (Nontrivial G → ∀ p : ℕ, p.Prime →
      ∃ H : Subgroup G, H.Normal ∧ (∃ a : ℕ, H.index = p ^ a) ∧
        ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ IsFreeGroup χ.ker) ∧
    (∀ j : ℕ, 2 ≤ j →
      Limits.IsZero (groupHomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) j)) ∧
    (let d := projectiveDimension (Bounds.constantIntegers G)
     (Subsingleton G → d = 0) ∧ (Nontrivial G → IsFreeGroup G → d = 1) ∧
       (¬ IsFreeGroup G → d = 2)) ∧
    (∀ L : Subgroup G, L.FG → Group.IsFinitelyPresented L) ∧
    (∀ L : Subgroup G, L.FG → HasThinTriangles L) ∧
    (∃ H : Subgroup G, H.FiniteIndex ∧ HasFiniteSpecialComplex H) ∧
    (∃ N : ℕ, 0 < N ∧ ∃ f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ, Function.Injective f) := by
  have H := h.conclusion
  exact ⟨H.cover,H.A,Bounds.integer_dimension h,H.C,h.subgroup_thin_triangles,
    H.E_special.finite_complex,H.E_linear.positive⟩

end Parafree
