module

public import Parafree.LayerGrade
public import Parafree.FractionGraph
import Lean.Elab.Tactic.Omega

/-!
# The graph of expansion on finite homogeneous sums
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

open HahnSeries

namespace Layer

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {L : Layer H J Γ} {X Y : D⟦Γ⟧}

/-- The selected representative is included in the homogeneous component. -/
inductive Base (L : Layer H J Γ) (σ : G →* D) : D → D⟦Γ⟧ → Prop where
  | zero : Base L σ 0 0
  | term {a : D} {g : G} : g ∈ J → a ∈ hull σ H →
      Base L σ (a*σ g) (single (L.deg g) (a*σ g))
  | add {a b : D} {A B : D⟦Γ⟧} : Base L σ a A → Base L σ b B → Base L σ (a+b) (A+B)

omit [IsOrderedAddMonoid Γ] in
theorem Base.dom (h : L.Base σ x X) : Poly σ H J x := by
  induction h with
  | zero => exact .zero
  | term hg ha => exact .single hg ha
  | add _ _ h₁ h₂ => exact .add h₁ h₂

omit [IsOrderedAddMonoid Γ] in
theorem onto (L : Layer H J Γ) (h : Poly σ H J x) : ∃ X, L.Base σ x X := by
  induction h with
  | zero => exact ⟨_,.zero⟩
  | single hg ha => exact ⟨_,.term hg ha⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    exact ⟨_,.add hA hB⟩

omit [IsOrderedAddMonoid Γ] in
theorem Base.one (L : Layer H J Γ) (σ : G →* D) : L.Base σ 1 1 := by
  simpa only [L.one,map_one,mul_one,single_zero_one] using
    Base.term (L := L) J.one_mem (show (1:D) ∈ hull σ H from one_mem _)

omit [IsOrderedAddMonoid Γ] in
theorem Base.neg (h : L.Base σ x X) : L.Base σ (-x) (-X) := by
  induction h with
  | zero => rw [neg_zero,neg_zero];exact .zero
  | term hg ha => rw [← single_neg,← neg_mul];exact .term hg (neg_mem ha)
  | add _ _ h₁ h₂ => rw [neg_add,neg_add];exact .add h₁ h₂

theorem Base.mul [H.Normal] (h : L.Base σ x X) (k : L.Base σ y Y) :
    L.Base σ (x*y) (X*Y) := by
  induction h with
  | zero => rw [zero_mul,zero_mul];exact .zero
  | add _ _ h₁ h₂ => rw [add_mul,add_mul];exact .add h₁ h₂
  | @term a g hg ha =>
    induction k with
    | zero => rw [mul_zero,mul_zero];exact .zero
    | add _ _ h₁ h₂ => rw [mul_add,mul_add];exact .add h₁ h₂
    | @term b t ht hb =>
      have he : a*σ g*(b*σ t) = a*conj σ g b*σ (g*t) := by
        rw [mul_assoc,← mul_assoc (σ g),move_across σ g b,mul_assoc (conj σ g b),
          ← map_mul,← mul_assoc]
      rw [single_mul_single,he,← L.prod _ hg _ ht]
      exact .term (J.mul_mem hg ht) (mul_mem ha (conj_mem _ hb))

omit [IsOrderedAddMonoid Γ] in
theorem Base.good [H.Normal] (h : L.Base σ x X) :
    (L.grade (Coeff.full σ H)).Good X := by
  induction h with
  | zero => exact Skew.Grade.zero _
  | term hg ha => exact Skew.Grade.single _ (L.special (Coeff.full σ H) hg ha)
  | add _ _ h₁ h₂ => exact h₁.add h₂

omit [IsOrderedAddMonoid Γ] in
theorem Base.sum (h : L.Base σ x X) :
    ∃ S : Finset Γ, ∀ T : Finset Γ, S ⊆ T → ∑ n ∈ T, X.coeff n = x := by
  classical
  induction h with
  | zero => exact ⟨∅,fun _ _ => by simp⟩
  | @term a g hg ha =>
    refine ⟨{L.deg g},fun T hT => ?_⟩
    have hh := Finset.singleton_subset_iff.mp hT
    rw [Finset.sum_eq_single_of_mem _ hh]
    · simp
    intro j _ hj
    simp [hj]
  | add _ _ h₁ h₂ =>
    obtain ⟨S,hS⟩ := h₁
    obtain ⟨U,hU⟩ := h₂
    refine ⟨S ∪ U,fun T hT => ?_⟩
    simp only [coeff_add,Finset.sum_add_distrib,hS T (Finset.subset_union_left.trans hT),
      hU T (Finset.subset_union_right.trans hT)]

end Layer

end Parafree.Fractions
