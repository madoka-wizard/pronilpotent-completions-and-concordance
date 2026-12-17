module

public import Parafree.AffineTree
public import Parafree.LaurentWindow
public import Mathlib.Data.Set.Finite.Lattice
import Lean.Elab.Tactic.Omega

/-!
# Two-sided truncation of the derivation

The two copies of the integer line are kept disjoint. Coefficients outside
the retained intervals are zero, so the resulting group-ring module is
still free, including when one of the two intervals is empty.
-/

@[expose] public section

namespace Parafree

open MulAction

universe u v w z

variable {K : Type u} [Group K] {p : ℕ} {D : Type w} [DivisionRing D]
  {X : Type z} [AddCommGroup X] [Module D X] {ι : Type v}

abbrev Slices (ι : Type v) := (ι × ℤ) ⊕ (ι × ℤ)

/-- The input after the choice of a character and a common right denominator.
Only the values of the derivation on its kernel are needed here. -/
structure IntegralExpansion (K : Type u) [Group K] (p : ℕ) (W : LaurentWindow D X ι) where
  embed : GroupRing K p →+* D
  faithful : Function.Injective embed
  b : K → X
  product : ∀ g h : K, b (g * h) = b g + embed (regular K p g) • b h
  plus_integral : ∀ g i n, ∃ a, embed a = W.plus i n (b g)
  minus_integral : ∀ g i n, ∃ a, embed a = W.minus i n (b g)
  plus_lower : ∀ g i, ∃ l, ∀ n < l, W.plus i n (b g) = 0
  minus_upper : ∀ g i, ∃ u, ∀ n ≥ u, W.minus i n (b g) = 0
  common : ∀ g, W.rightMul (b g) ∈ W.polynomial

namespace IntegralExpansion

variable {W : LaurentWindow D X ι} (d : IntegralExpansion K p W)

noncomputable def cut (g : K) : Slices ι → GroupRing K p
  | .inl (i, n) => if n < W.upper then Classical.choose (d.plus_integral g i n) else 0
  | .inr (i, n) => if 0 ≤ n then Classical.choose (d.minus_integral g i n) else 0

theorem cut_plus (g : K) (i : ι) (n : ℤ) :
    d.embed (d.cut g (.inl (i,n))) = if n < W.upper then W.plus i n (d.b g) else 0 := by
  by_cases hn : n < W.upper
  · rw [cut, if_pos hn, if_pos hn]
    exact Classical.choose_spec (d.plus_integral _ _ _)
  · rw [cut, if_neg hn, if_neg hn, map_zero]

theorem cut_minus (g : K) (i : ι) (n : ℤ) :
    d.embed (d.cut g (.inr (i,n))) = if 0 ≤ n then W.minus i n (d.b g) else 0 := by
  by_cases hn : 0 ≤ n
  · rw [cut, if_pos hn, if_pos hn]
    exact Classical.choose_spec (d.minus_integral _ _ _)
  · rw [cut, if_neg hn, if_neg hn, map_zero]

private theorem finite_index_interval (a b : ℤ) :
    {n : ℤ | a ≤ n ∧ n < b}.Finite := by
  let f (i : Fin (b - a).toNat) := a + (i.val : ℤ)
  apply (Set.finite_range f).subset
  intro n hn
  obtain ⟨hl, hu⟩ := hn
  refine ⟨⟨(n - a).toNat, by omega⟩, ?_⟩
  dsimp [f]
  omega

theorem finite_support [Finite ι] (g : K) : (Function.support (d.cut g)).Finite := by
  choose l hl using d.plus_lower g
  choose u hu using d.minus_upper g
  let L (i : ι) : Set (Slices ι) :=
    (fun n => Sum.inl (i, n)) '' {n : ℤ | l i ≤ n ∧ n < W.upper}
  let R (i : ι) : Set (Slices ι) :=
    (fun n => Sum.inr (i, n)) '' {n : ℤ | 0 ≤ n ∧ n < u i}
  have hL : (⋃ i, L i).Finite :=
    Set.finite_iUnion (fun i => (finite_index_interval _ _).image _)
  have hR : (⋃ i, R i).Finite :=
    Set.finite_iUnion (fun i => (finite_index_interval _ _).image _)
  apply (hL.union hR).subset
  rintro (⟨i, n⟩ | ⟨i, n⟩) h
  · have hn : d.embed (d.cut g (.inl (i, n))) ≠ 0 :=
      fun he => h (d.faithful (he.trans d.embed.map_zero.symm))
    rw [d.cut_plus] at hn
    by_cases hcut : n < W.upper
    · rw [if_pos hcut] at hn
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, n, ⟨le_of_not_gt (fun h => hn (hl i n h)), hcut⟩, rfl⟩)
    · exact (hn (if_neg hcut)).elim
  · have hn : d.embed (d.cut g (.inr (i, n))) ≠ 0 :=
      fun he => h (d.faithful (he.trans d.embed.map_zero.symm))
    rw [d.cut_minus] at hn
    by_cases hcut : 0 ≤ n
    · rw [if_pos hcut] at hn
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, n, ⟨hcut, lt_of_not_ge (fun h => hn (hu i n h))⟩, rfl⟩)
    · exact (hn (if_neg hcut)).elim

theorem cut_mul (g h : K) (j : Slices ι) :
    d.cut (g * h) j = d.cut g j + regular K p g * d.cut h j := by
  apply d.faithful
  rw [map_add, map_mul]
  rcases j with ⟨i,n⟩ | ⟨i,n⟩
  · rw [d.cut_plus, d.cut_plus, d.cut_plus, d.product]
    split <;> simp
  · rw [d.cut_minus, d.cut_minus, d.cut_minus, d.product]
    split <;> simp

variable [Finite ι]

noncomputable def cocycle : FreeCocycle K p (Slices ι) where
  val g := Finsupp.ofSupportFinite _ (d.finite_support g)
  mul g h := Finsupp.ext (fun j => d.cut_mul g h j)

theorem vertex_plus {v : d.cocycle.Vertex} {g : K} (hg : g ∈ stabilizer K v)
    (i : ι) (n : ℤ) (hn : n < W.upper) :
    d.embed (regular K p g) * d.embed (v.coord (.inl (i,n))) + W.plus i n (d.b g) =
      d.embed (v.coord (.inl (i,n))) := by
  have he := d.cocycle.fixed hg (.inl (i,n))
  change regular K p g * v.coord (.inl (i,n)) + d.cut g (.inl (i,n)) = _ at he
  have ha := congrArg d.embed he
  rw [map_add, map_mul, d.cut_plus, if_pos hn] at ha
  exact ha

theorem vertex_minus {v : d.cocycle.Vertex} {g : K} (hg : g ∈ stabilizer K v)
    (i : ι) (n : ℤ) (hn : 0 ≤ n) :
    d.embed (regular K p g) * d.embed (v.coord (.inr (i,n))) + W.minus i n (d.b g) =
      d.embed (v.coord (.inr (i,n))) := by
  have he := d.cocycle.fixed hg (.inr (i,n))
  change regular K p g * v.coord (.inr (i,n)) + d.cut g (.inr (i,n)) = _ at he
  have ha := congrArg d.embed he
  rw [map_add, map_mul, d.cut_minus, if_pos hn] at ha
  exact ha

end IntegralExpansion

end Parafree
