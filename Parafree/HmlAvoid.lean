module

public import Parafree.HmlCardinality
import Lean.Elab.Tactic.Omega

/-!
# Choosing a new vector outside all forbidden spans
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Cardinal Family

variable {A : Type} [AddCommGroup A]

def multiples (A : Type) [AddCommGroup A] (p : ℕ) : Submodule ℤ A :=
  LinearMap.range (p • (LinearMap.id : A →ₗ[ℤ] A))

theorem mem_mult {x : A} {p : ℕ} : x ∈ multiples A p ↔ ∃ w, x = p • w :=
  ⟨fun ⟨w,hw⟩ => ⟨w,hw.symm⟩,fun ⟨w,hw⟩ => ⟨w,hw.symm⟩⟩

theorem mult_mem (p : ℕ) (x : A) : p • x ∈ multiples A p := mem_mult.mpr ⟨x,rfl⟩

theorem cancel_coprime {p : ℕ} {n : ℤ} {x : A} {U : Submodule ℤ A}
    (hu : multiples A p ≤ U) (hc : IsCoprime (p : ℤ) n) (hx : n • x ∈ U) :
    x ∈ U := by
  obtain ⟨a,b,he⟩ := hc
  have hh : (a * p + b * n) • x ∈ U := by
    rw [add_smul,mul_smul,mul_smul,natCast_zsmul]
    exact U.add_mem (U.smul_mem a (hu (mult_mem p x))) (U.smul_mem b hx)
  rwa [he,one_smul] at hh

def Sparse (z : Bits → A) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ t, Set.Countable {s | z s - z t ∈ multiples A p}

variable {z : Bits → A}

theorem Sparse.test (hz : Sparse z) {p : ℕ} (hp : p.Prime) (S : Set Bits)
    (h : ∀ s ∈ S, ∀ t ∈ S, z s - z t ∈ multiples A p) : S.Countable := by
  rcases S.eq_empty_or_nonempty with he|⟨t,ht⟩
  · rw [he]; exact Set.countable_empty
  · exact (hz _ hp t).mono (fun s hs => h s hs t ht)

theorem Sparse.residues (hz : Sparse z) (a : A) (m : ℕ) (p : Nat.Primes) (v : A) :
    Set.Countable {s | p.val.Coprime m ∧ a + m • z s - v ∈ multiples A p.val} := by
  apply hz.test p.property
  rintro s ⟨hc,hs⟩ t ⟨_,ht⟩
  have he := (multiples A p.val).sub_mem hs ht
  rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,← smul_sub] at he
  apply cancel_coprime le_rfl (Nat.isCoprime_iff_coprime.mpr hc)
  rwa [natCast_zsmul]

variable [IsAddTorsionFree A]

theorem Sparse.exact_values (hz : Sparse z) (a : A) {m : ℕ} (hm : m ≠ 0)
    (n : ℤ) (v : A) :
    Set.Countable {s | n ≠ 0 ∧ n • (a + m • z s) = v} := by
  apply hz.test Nat.prime_two
  rintro s ⟨hn,hs⟩ t ⟨_,ht⟩
  have he := nsmul_right_injective hm
    (add_left_cancel ((zsmul_right_injective hn) (hs.trans ht.symm)))
  rw [he,sub_self]
  exact Submodule.zero_mem _

def Fresh (U L : Submodule ℤ A) (x : A) : Prop :=
  (∀ n : ℤ, n ≠ 0 → n • x ∉ U) ∧
  ∀ p : ℕ, p.Prime → x ∉ L ⊔ multiples A p

/-- All excluded fibres are countable, with a single cardinal bound on
the family of fibres, independent of the prime. -/
theorem Sparse.avoid (hz : Sparse z) {U L : Submodule ℤ A}
    (hu : #U < continuum) (hl : #L < continuum) (a : A) {m : ℕ} (hm : m ≠ 0)
    (ha : ∀ p : ℕ, p.Prime → ¬ p.Coprime m → a ∉ L ⊔ multiples A p) :
    ∃ s, Fresh U L (a + m • z s) := by
  let J := ℤ × U
  let K := Nat.Primes × L
  let E (i : J) : Set Bits := {s | i.1 ≠ 0 ∧ i.1 • (a + m • z s) = i.2.val}
  let D (i : K) : Set Bits := {s | i.1.val.Coprime m ∧
    a + m • z s - i.2.val ∈ multiples A i.1.val}
  have he := small_exclusions (J := J) (small_prod (mk_int.trans_lt uncountable) hu) E
    (fun i => hz.exact_values a hm _ _)
  have hd := small_exclusions (J := K)
    (small_prod (lt_of_le_of_lt mk_le_aleph0 uncountable) hl) D
    (fun i => hz.residues a m _ _)
  have hs := small_union he hd
  have hex : ∃ s : Bits, s ∉ (⋃ i, E i) ∪ (⋃ i, D i) := by
    by_contra! h
    exact (not_lt_of_ge (mk_le_of_injective
      (show Function.Injective (fun s => (⟨s,h s⟩ : ↥((⋃ i, E i) ∪ (⋃ i, D i))))
        from fun _ _ e => congrArg Subtype.val e))) hs
  obtain ⟨s,hs⟩ := hex
  refine ⟨s,fun n hn hv => hs (.inl (Set.mem_iUnion.mpr
    ⟨(n,⟨_,hv⟩),hn,rfl⟩)),fun p hp hx => ?_⟩
  by_cases hc : p.Coprime m
  · obtain ⟨v,hv,w,hw,heq⟩ := Submodule.mem_sup.mp hx
    apply hs
    refine .inr (Set.mem_iUnion.mpr ⟨(⟨p,hp⟩,⟨v,hv⟩),hc,?_⟩)
    change a + m • z s - v ∈ multiples A p
    rwa [← heq,add_sub_cancel_left]
  · have hm' := mt hp.coprime_iff_not_dvd.mpr hc
    obtain ⟨d,rfl⟩ := not_not.mp hm'
    apply ha p hp hc
    have hmem : (p*d) • z s ∈ multiples A p := by
      rw [mul_smul]; exact mult_mem _ _
    exact (Submodule.add_mem_iff_left _ (le_sup_right (a := L) hmem)).mp hx

end Parafree.Pro.Homology.Simultaneous
