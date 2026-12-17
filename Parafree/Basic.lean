module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Parafree

universe u

variable (G : Type u) [Group G]

/-- In the indexing of the paper, this is γ_(n+1). -/
abbrev lowerCentral (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

/-- Residual nilpotence and the abstract isomorphism type of each nilpotent quotient. -/
def IsParafree (r : ℕ) : Prop :=
  (⨅ n : ℕ, lowerCentral G n) = ⊥ ∧
    ∀ n : ℕ,
      Nonempty ((G ⧸ lowerCentral G n) ≃*
        (FreeGroup (Fin r) ⧸ lowerCentral (FreeGroup (Fin r)) n))

/-- The conclusion of the paper's main theorem for a fixed prime. -/
def HasFreeKernelCover (p : ℕ) : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ (∃ a : ℕ, H.index = p ^ a) ∧
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ IsFreeGroup χ.ker

/-- Separation of nonidentity elements by finite p-groups. -/
def ResiduallyP (p : ℕ) : Prop :=
  ∀ x : G, x ≠ 1 →
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q),
      IsPGroup p Q ∧ ∃ f : G →* Q, f x ≠ 1

variable {G}

theorem commutator_eq_bot_of_isParafree_of_commutative_freeGroup {r : ℕ}
    [IsMulCommutative (FreeGroup (Fin r))] (hG : IsParafree G r) :
    commutator G = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← hG.1]
  apply le_iInf
  intro n
  obtain ⟨e⟩ := hG.2 n
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
  refine ⟨⟨fun x y => e.injective ?_⟩⟩
  rw [map_mul, map_mul]
  let q := QuotientGroup.mk' (lowerCentral (FreeGroup (Fin r)) n)
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup (Fin r)) n) (e x)
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup (Fin r)) n) (e y)
  change q a = e x at ha
  change q b = e y at hb
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm' a b]

private noncomputable def lowerCentralOneEquiv (A : Type*) [Group A]
    (h : commutator A = ⊥) : (A ⧸ lowerCentral A 1) ≃* A :=
  (QuotientGroup.quotientMulEquivOfEq
    ((Subgroup.top_lowerCentralSeries_one (G := A)).trans h)).trans
      QuotientGroup.quotientBot

theorem nonempty_equiv_freeGroup_of_isParafree_of_commutative_freeGroup {r : ℕ}
    [IsMulCommutative (FreeGroup (Fin r))] (hG : IsParafree G r) :
    Nonempty (G ≃* FreeGroup (Fin r)) := by
  obtain ⟨e⟩ := hG.2 1
  exact ⟨(lowerCentralOneEquiv G
    (commutator_eq_bot_of_isParafree_of_commutative_freeGroup hG)).symm.trans
      (e.trans (lowerCentralOneEquiv _ (commutator_eq_bot _)))⟩

theorem subsingleton_of_isParafree_zero (hG : IsParafree G 0) : Subsingleton G := by
  let _ : IsMulCommutative (FreeGroup (Fin 0)) := ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨e⟩ := nonempty_equiv_freeGroup_of_isParafree_of_commutative_freeGroup hG
  exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩

theorem nonempty_equiv_int_of_isParafree_one (hG : IsParafree G 1) :
    Nonempty (G ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_equiv_freeGroup_of_isParafree_of_commutative_freeGroup hG
  exact ⟨e.trans FreeGroup.mulEquivIntOfUnique⟩

theorem hasFreeKernelCover_of_isParafree_one (hG : IsParafree G 1) (p : ℕ) :
    HasFreeKernelCover G p := by
  obtain ⟨e⟩ := nonempty_equiv_int_of_isParafree_one hG
  let f : (⊤ : Subgroup G) ≃* Multiplicative ℤ :=
    (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).trans e
  refine ⟨⊤, inferInstance, ⟨0, by simp⟩, f.toMonoidHom, f.surjective, ?_⟩
  let _ : Unique f.toMonoidHom.ker :=
    { default := 1
      uniq := fun x => Subtype.ext (f.injective (by
        change f x.val = f 1
        rw [map_one]
        exact x.property)) }
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* f.toMonoidHom.ker)

theorem hasFreeKernelCover_of_isParafree_rank_le_one [Nontrivial G]
    {r : ℕ} (hG : IsParafree G r) (hr : r ≤ 1) (p : ℕ) : HasFreeKernelCover G p := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    exact hxy ((subsingleton_of_isParafree_zero hG).elim x y)
  have hr1 : r = 1 := by omega
  subst r
  exact hasFreeKernelCover_of_isParafree_one hG p

theorem eq_one_of_pow_eq_one_of_residually_all_primes
    (hG : ∀ p : ℕ, p.Prime → ResiduallyP G p)
    {x : G} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  by_contra hne
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hGroup, hFinite, hQ, f, hf⟩ := hG p hp x hne
  let _ : Group Q := hGroup
  let _ : Finite Q := hFinite
  have hpow : f x ^ n = 1 := by rw [← map_pow, hx, map_one]
  have hdvd := (hQ.dvd_orderOf hf).trans (orderOf_dvd_of_pow_eq_one hpow)
  exact (not_le_of_gt (show n < p by omega)) (Nat.le_of_dvd hn hdvd)

theorem eq_bot_of_finite_subgroup_of_residually_all_primes
    (hG : ∀ p : ℕ, p.Prime → ResiduallyP G p)
    (S : Subgroup G) [Finite S] : S = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  let a : S := ⟨x, hx⟩
  have ha := pow_orderOf_eq_one a
  have hxone := eq_one_of_pow_eq_one_of_residually_all_primes hG (x := x) (orderOf_pos a)
    (by simpa [a] using congrArg S.subtype ha)
  simpa only [Subgroup.mem_bot] using hxone

theorem no_int_pair_embedding_of_cyclic_centralizers
    (hcyclic : ∀ g : G, g ≠ 1 → IsCyclic (Subgroup.centralizer ({g} : Set G)))
    (f : (Multiplicative ℤ × Multiplicative ℤ) →* G) : ¬ Function.Injective f := by
  intro hf
  let x : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd 1, 1)
  have hx : x ≠ 1 := by
    intro he
    have h : (1 : ℤ) = 0 := congrArg (fun y => Multiplicative.toAdd y.1) he
    omega
  have hfx : f x ≠ 1 := by
    intro he
    exact hx (hf (he.trans f.map_one.symm))
  let C := Subgroup.centralizer ({f x} : Set G)
  let _ : IsCyclic C := hcyclic (f x) hfx
  have hfC (y : Multiplicative ℤ × Multiplicative ℤ) : f y ∈ C := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← map_mul, ← map_mul, mul_comm y x]
  exact not_isCyclic_prod_of_infinite_nontrivial _ _
    (isCyclic_of_injective (f.codRestrict C hfC) (fun _ _ h => hf (congrArg Subtype.val h)))

/-- Positive exponent greater than one is excluded in the
Baumslag–Solitar relation by residual separation at a prime dividing the exponent. -/
theorem eq_one_of_conjugate_pow_of_residually_all_primes
    (hG : ∀ p : ℕ, p.Prime → ResiduallyP G p)
    {x s : G} {d : ℕ} (hd : 1 < d) (hrel : s * x * s⁻¹ = x ^ d) : x = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hGroup, hFinite, hQ, f, hf⟩ := hG p hp x hne
  let _ : Group Q := hGroup
  let _ : Finite Q := hFinite
  have hrel' : f s * f x * (f s)⁻¹ = f x ^ d := by
    simpa only [map_mul, map_inv, map_pow] using congrArg f hrel
  have hs : SemiconjBy (f s) (f x) (f x ^ d) := by
    change f s * f x = f x ^ d * f s
    rw [← hrel', mul_assoc (f s * f x), inv_mul_cancel, mul_one]
  have hord := hs.orderOf_eq (f s)
  rw [orderOf_pow] at hord
  have hgcd : 1 < (orderOf (f x)).gcd d :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (orderOf_pos _))
      (Nat.dvd_gcd (hQ.dvd_orderOf hf) hpd))
  exact (ne_of_gt (Nat.div_lt_self (orderOf_pos (f x)) hgcd)) hord

end Parafree
