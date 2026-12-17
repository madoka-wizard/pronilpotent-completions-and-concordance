module

public import Parafree.ModelHull
public import Parafree.HullAction
import Lean.Elab.Tactic.Omega

/-!
# Finite sums over the prime field and their supports
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {S U : Set G} {p : ℕ}

inductive Terms (σ : G →* D) (S : Set G) : D → Prop where
  | zero : Terms σ S 0
  | term {g : G} (n : ℕ) : g ∈ S → Terms σ S ((n:D)*σ g)
  | add {u v : D} : Terms σ S u → Terms σ S v → Terms σ S (u+v)

namespace Terms

theorem mono (hx : Terms σ S x) (h : S ⊆ U) : Terms σ U x := by
  induction hx with
  | zero => exact .zero
  | term n hg => exact .term n (h hg)
  | add _ _ h₁ h₂ => exact .add h₁ h₂

theorem finite (hx : Terms σ S x) : ∃ U : Set G, U.Finite ∧ U ⊆ S ∧ Terms σ U x := by
  induction hx with
  | zero => exact ⟨∅,Set.finite_empty,Set.empty_subset _,.zero⟩
  | @term g n hg => exact ⟨{g},Set.finite_singleton _,Set.singleton_subset_iff.mpr hg,
      .term n (Set.mem_singleton g)⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A,hA,hA',ha⟩ := h₁
    obtain ⟨B,hB,hB',hb⟩ := h₂
    exact ⟨A ∪ B,hA.union hB,Set.union_subset hA' hB',
      .add (ha.mono Set.subset_union_left) (hb.mono Set.subset_union_right)⟩

theorem into (hx : Terms σ S x) {R : Subring D} (h : ∀ g ∈ S, σ g ∈ R) : x ∈ R := by
  induction hx with
  | zero => exact R.zero_mem
  | term n hg => exact R.mul_mem (natCast_mem R n) (h _ hg)
  | add _ _ h₁ h₂ => exact R.add_mem h₁ h₂

theorem mem_hull (hx : Terms σ S x) (h : S ⊆ H) : x ∈ hull σ H :=
  hx.into (R := (hull σ H).toSubring) fun _ hg => in_hull (h hg)

theorem conjugate (hx : Terms σ S x) (g : G) :
    Terms σ ((fun t => g*t*g⁻¹) '' S) (conj σ g x) := by
  induction hx with
  | zero => rw [map_zero];exact .zero
  | term n ht => rw [map_mul,map_natCast,conj_act];exact .term n ⟨_,ht,rfl⟩
  | add _ _ h₁ h₂ => rw [map_add];exact .add h₁ h₂

theorem right (hx : Terms σ S x) (g : G) :
    Terms σ ((fun t => t*g) '' S) (x*σ g) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | term n ht => rw [mul_assoc,← map_mul];exact .term n ⟨_,ht,rfl⟩
  | add _ _ h₁ h₂ => rw [add_mul];exact .add h₁ h₂

theorem one_term (hx : Terms σ S x) {g : G} (hg : ∀ t ∈ S, t = g) :
    ∃ n : ℕ, x = (n:D)*σ g := by
  induction hx with
  | zero => exact ⟨0,by simp⟩
  | term n ht => exact ⟨n,by rw [hg _ ht]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a,rfl⟩ := h₁
    obtain ⟨b,rfl⟩ := h₂
    exact ⟨a+b,by rw [Nat.cast_add,add_mul]⟩

theorem nonempty (hx : Terms σ S x) (hn : x ≠ 0) : S.Nonempty := by
  induction hx with
  | zero => exact False.elim (hn rfl)
  | term n hg => exact ⟨_,hg⟩
  | @add a b _ _ h₁ h₂ =>
    by_cases ha : a = 0
    · exact h₂ (by simpa only [ha,zero_add] using hn)
    exact h₁ ha

end Terms

end Parafree.Fractions
