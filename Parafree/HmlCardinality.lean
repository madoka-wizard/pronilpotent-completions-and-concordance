module

public import Parafree.HmlDetection
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Lean.Elab.Tactic.Omega

/-!
# Size of the bar complex and of the sets of excluded indices
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Cardinal Family Surface

/-- This is the continuum, with a specific indexing set. -/
abbrev continuum : Cardinal.{0} := #Bits
abbrev Index := continuum.ord.ToType

theorem continuum_eq : continuum = 2 ^ ℵ₀ := by
  rw [continuum,Bits,mk_arrow,lift_id,lift_id,mk_bool,mk_nat]

theorem uncountable : ℵ₀ < continuum := by
  rw [continuum_eq]
  exact cantor _

theorem index_size : #Index = continuum := mk_ord_toType _

theorem mk_times {A B : Type} {c : Cardinal} (hc : ℵ₀ ≤ c)
    (ha : #A ≤ c) (hb : #B ≤ c) : #(A × B) ≤ c := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' ha hb).trans (mul_eq_self hc).le

theorem finsupp_bound {ι R : Type} [Zero R] [Infinite R] {c : Cardinal}
    (hi : #ι ≤ c) (hr : #R ≤ c) : #(ι →₀ R) ≤ c := by
  rcases isEmpty_or_nonempty ι with h|h
  · have : Subsingleton (ι →₀ R) :=
      ⟨fun f g => Finsupp.ext (fun i => isEmptyElim i)⟩
    exact (mk_le_aleph0 (α := ι →₀ R)).trans ((aleph0_le_mk R).trans hr)
  rw [mk_finsupp_of_infinite']
  exact max_le hi hr

theorem completion_bound (α : Type) [Countable α] : #(P α) ≤ continuum := by
  classical
  have hc : Countable (FreeGroup α) := FreeGroup.toWord_injective.countable
  let _ : ∀ i, Countable (Stage (FreeGroup α) i) := fun i =>
    (QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) i)).countable
  choose e he using fun i => Countable.exists_injective_nat (Stage (FreeGroup α) i)
  let f : P α → (ℕ → ℕ) := fun x i => e i (proj _ i x)
  have hi : Function.Injective f :=
    fun _ _ h => coord_ext (fun i => he i (congrFun h i))
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,mk_nat]
  refine (power_le_power_right (cantor ℵ₀).le).trans ?_
  rw [← power_mul,aleph0_mul_aleph0,continuum_eq]

theorem second_bound (α : Type) [Countable α] : #(second ℤ (P α)) ≤ continuum := by
  let M := trivial ℤ (P α)
  have hs : Function.Surjective ((groupHomology.H2π M) : _ → _) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine (mk_le_of_surjective hs).trans ?_
  refine (mk_subtype_le (fun x => x ∈ groupHomology.cycles₂ M)).trans ?_
  exact finsupp_bound (mk_times uncountable.le (completion_bound α) (completion_bound α))
    (mk_int.le.trans uncountable.le)

theorem span_small {A : Type} [AddCommGroup A] {s : Set A}
    (hs : #s < continuum) : #(Submodule.span ℤ s) < continuum := by
  let v : s → A := Subtype.val
  have h : Set.range v = s := Subtype.range_coe
  rw [← h,← Finsupp.range_linearCombination]
  have hi : #((Finsupp.linearCombination ℤ v).range) ≤ #(s →₀ ℤ) := mk_range_le
  exact lt_of_le_of_lt (hi.trans (finsupp_bound (le_max_left #s ℵ₀)
    (mk_int.le.trans (le_max_right #s ℵ₀)))) (max_lt hs uncountable)

theorem small_prod {A B : Type} (ha : #A < continuum) (hb : #B < continuum) :
    #(A × B) < continuum := by
  let c := max ℵ₀ (max #A #B)
  have hc : c < continuum := max_lt uncountable (max_lt ha hb)
  exact lt_of_le_of_lt (mk_times (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))) hc

theorem small_union {s t : Set Bits} (hs : #s < continuum) (ht : #t < continuum) :
    #(s ∪ t : Set Bits) < continuum := by
  let c := max ℵ₀ (max #s #t)
  have hc : c < continuum := max_lt uncountable (max_lt hs ht)
  have hs' : #s ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have ht' : #t ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have he : c+c = c := by rw [add_eq_max (show ℵ₀ ≤ c from le_max_left _ _),max_self]
  exact lt_of_le_of_lt ((mk_union_le s t).trans ((add_le_add hs' ht').trans he.le)) hc

/-- The uniform countable bound is sufficient even for singular cardinals. -/
theorem small_exclusions {J : Type} (hj : #J < continuum)
    (bad : J → Set Bits) (hb : ∀ i, (bad i).Countable) :
    #(⋃ i, bad i) < continuum := by
  rcases isEmpty_or_nonempty J with h|h
  · rw [Set.iUnion_of_empty]
    exact lt_of_le_of_lt mk_le_aleph0 uncountable
  have hu : (⨆ i, #(bad i)) ≤ ℵ₀ := ciSup_le fun i => mk_le_aleph0_iff.mpr (hb i)
  refine lt_of_le_of_lt ((mk_iUnion_le bad).trans
    (mul_le_mul' (le_max_left #J ℵ₀) (hu.trans (le_max_right #J ℵ₀)))) ?_
  rw [mul_eq_self (le_max_right _ _)]
  exact max_lt hj uncountable

end Parafree.Pro.Homology.Simultaneous
