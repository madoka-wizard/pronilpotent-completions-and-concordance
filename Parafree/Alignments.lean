module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Group.Basic
import Lean.Elab.Tactic.Omega

/-!
# Alignment of finitely many moving points in a group

When several translated terms coincide, combining their coefficients
cannot increase the support. We extract one configuration into which
all coincidences of a later configuration transfer, for each finite test.
-/

@[expose] public section

namespace Parafree.Cuts

universe u v w

variable {I : Type u} {G : Type v} {M : Type w}

theorem stabilize [Finite I] (f : ℕ → I → G) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ i : I, ∀ b : G,
      (∀ n ∈ S, f n i = b) ∨ {n ∈ S | f n i = b}.Finite := by
  classical
  suffices ∀ T : Set I, T.Finite → ∃ S : Set ℕ, S.Infinite ∧ ∀ i ∈ T, ∀ b : G,
      (∀ n ∈ S, f n i = b) ∨ {n ∈ S | f n i = b}.Finite by
    simpa using this Set.univ (Set.finite_univ)
  intro T hT
  induction T,hT using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ,Set.infinite_univ,by simp⟩
  | @insert i T _ _ ih =>
    obtain ⟨S,hs,h⟩ := ih
    obtain ⟨R,hr,hrs,hi⟩ :
        ∃ R : Set ℕ, R.Infinite ∧ R ⊆ S ∧ ∀ b : G,
          (∀ n ∈ R, f n i = b) ∨ {n ∈ R | f n i = b}.Finite := by
      by_cases he : ∃ b : G, {n ∈ S | f n i = b}.Infinite
      · obtain ⟨a,ha⟩ := he
        refine ⟨_,ha,fun _ hn => hn.1,fun b => ?_⟩
        rcases eq_or_ne a b with rfl | hn
        · exact Or.inl fun _ hm => hm.2
        exact Or.inr (Set.finite_empty.subset fun _ hm => False.elim
          (hn (hm.1.2.symm.trans hm.2)))
      · exact ⟨S,hs,Set.Subset.rfl,fun b => Or.inr (Classical.byContradiction
          fun hn => he ⟨b,hn⟩)⟩
    refine ⟨R,hr,?_⟩
    rintro j (rfl | hj) b
    · exact hi b
    rcases h j hj b with he | hf
    · exact Or.inl fun n hn => he n (hrs hn)
    exact Or.inr (hf.subset fun _ hn => ⟨hrs hn.1,hn.2⟩)

variable [Group G]

def position (a : I → G) (q : I × G) := a q.1 * q.2

theorem position_eq (a : I → G) (q r : I × G) :
    position a q = position a r ↔ (a q.1)⁻¹ * a r.1 = q.2 * r.2⁻¹ := by
  rw [position,position,inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq,eq_comm]

theorem align [Finite I] (b : ℕ → I → G) :
    ∃ n : ℕ, ∀ T : Finset (I × G), ∃ m > n, ∀ q ∈ T, ∀ r ∈ T,
      position (b m) q = position (b m) r → position (b n) q = position (b n) r := by
  obtain ⟨S,hS,h⟩ := stabilize (fun n (i : I × I) => (b n i.1)⁻¹ * b n i.2)
  obtain ⟨n,hn⟩ := hS.nonempty
  refine ⟨n,fun T => ?_⟩
  let bad (q r : I × G) : Set ℕ :=
    {m ∈ S | position (b m) q = position (b m) r ∧ position (b n) q ≠ position (b n) r}
  have hb (q r : I × G) : (bad q r).Finite := by
    rcases h (q.1,r.1) (q.2 * r.2⁻¹) with hall | hf
    · exact Set.finite_empty.subset fun _ hm =>
        False.elim (hm.2.2 ((position_eq _ _ _).mpr (hall _ hn)))
    exact hf.subset fun _ hm => ⟨hm.1,(position_eq _ _ _).mp hm.2.1⟩
  have hf : (⋃ q ∈ T, ⋃ r ∈ T, bad q r).Finite :=
    T.finite_toSet.biUnion fun q _ => T.finite_toSet.biUnion fun r _ => hb q r
  obtain ⟨m,hm,ho⟩ := hS.exists_notMem_finite ((Set.finite_Iic n).union hf)
  refine ⟨m,lt_of_not_ge (fun h => ho (Or.inl h)), ?_⟩
  intro q hq r hr he
  by_contra hne
  exact ho (Or.inr (Set.mem_biUnion hq (Set.mem_biUnion hr ⟨hm,he,hne⟩)))

theorem support_le_of_align [AddCommMonoid M] (a b : I → G) (u : I →₀ M)
    (h : ∀ i ∈ u.support, ∀ j ∈ u.support, b i = b j → a i = a j) :
    (u.mapDomain a).support.card ≤ (u.mapDomain b).support.card := by
  classical
  let f (g : G) := if he : ∃ i ∈ u.support, b i = g then a he.choose else 1
  have he : u.mapDomain a = (u.mapDomain b).mapDomain f := by
    rw [← Finsupp.mapDomain_comp]
    apply Finsupp.mapDomain_congr
    intro i hi
    have hex : ∃ j ∈ u.support, b j = b i := ⟨i,hi,rfl⟩
    simp only [Function.comp_apply, f, dif_pos hex]
    exact h i hi _ hex.choose_spec.1 hex.choose_spec.2.symm
  rw [he]
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

end Parafree.Cuts
