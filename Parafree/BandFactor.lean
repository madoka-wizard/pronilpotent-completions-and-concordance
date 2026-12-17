module

public import Parafree.FactorProducts
import Lean.Elab.Tactic.Omega

/-!
# Extending a minimum over an interval of consecutive translates
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {f g : G → D} {a d : D} {m : ℕ}

variable [IsFreeGroup G]

omit [IsFreeGroup G] in
theorem shifted_set (hy : Generates U (step α U) Y) (n : ℕ) :
    ∃ B : Finset G, B.card = Y.card ∧
      Generates (band α U n) (band α U (n+1)) B := by
  classical
  induction n with
  | zero => exact ⟨Y,rfl,hy⟩
  | succ n ih =>
    obtain ⟨B,hc,hB⟩ := ih
    refine ⟨B.image α,(Finset.card_image_of_injective B α.injective).trans hc,?_⟩
    rw [Finset.coe_image]
    exact shifted_generates hB

theorem band_basis (hr : ResiduallyP G 2) (hu : U.FG) (hd : D₀ ≤ U)
    (hy : Generates U (step α U) Y) (hm : Optimum α D₀ Y.card) (n : ℕ) :
    ∃ S : Set G, S.Finite ∧ Generates U (band α U n) S ∧ Extends U (band α U n) S ∧
      Generates (step α U) (band α U (n+1)) (α '' S) ∧
      Extends (step α U) (band α U (n+1)) (α '' S) := by
  classical
  induction n with
  | zero =>
    have empty (A : Subgroup G) : Generates A A ∅ ∧ Extends A A ∅ :=
      ⟨⟨le_rfl,Set.empty_subset _,fun h _ => h⟩,fun _ _ f _ hf =>
        ⟨f,hf,fun _ _ => rfl,fun _ h => h.elim⟩⟩
    refine ⟨∅,Set.finite_empty,(empty _).1,(empty _).2,?_⟩
    rw [Set.image_empty]
    exact empty _
  | succ n ih =>
    obtain ⟨S,hf,hS,he,hT,hE⟩ := ih
    obtain ⟨B,hc,hB⟩ := shifted_set hy n
    have eB := Diagram.relative_freeness hr (band_fg hu α n) (hd.trans band_initial)
      hB (hc.symm ▸ hm)
    let C := B.image α
    have hc' : C.card = Y.card :=
      (Finset.card_image_of_injective B α.injective).trans hc
    have hC : Generates (band α U (n+1)) (band α U (n+2)) C := by
      rw [show (C : Set G) = α '' (B : Set G) from Finset.coe_image]
      exact shifted_generates hB
    have eC := Diagram.relative_freeness hr (band_fg hu α (n+1)) (hd.trans band_initial)
      hC (hc'.symm ▸ hm)
    refine ⟨S ∪ (B : Set G),hf.union B.finite_toSet,hS.compose hB,
      he.compose eB hS.le hS.mem,?_⟩
    rw [Set.image_union,← show (C : Set G) = α '' (B : Set G) from Finset.coe_image]
    exact ⟨hT.compose hC,hE.compose eC hT.le hT.mem⟩

end Parafree.Coherence
