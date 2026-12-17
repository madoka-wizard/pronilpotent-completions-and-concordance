module

public import Parafree.HmlFreedom
import Lean.Elab.Tactic.Omega

/-!
# Unique divisibility of the quotient and its rational basis
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Cardinal Family
open scoped nonZeroDivisors

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem quotient_prime [IsAddTorsionFree A] (i : B →ₗ[ℤ] A) {p : ℕ} (hp : p.Prime)
    (hi : ∀ l, i l ∈ multiples A p → l ∈ multiples B p)
    (hs : ∀ a, a ∈ i.range ⊔ multiples A p) :
    Function.Bijective (fun x : A ⧸ i.range => p • x) := by
  constructor
  · intro x y he
    obtain ⟨a,ha⟩ := i.range.mkQ_surjective (x-y)
    have h : p • a ∈ i.range := by
      apply (Submodule.Quotient.mk_eq_zero i.range).mp
      change i.range.mkQ (p • a) = 0
      rw [map_nsmul,ha,smul_sub,sub_eq_zero]
      exact he
    obtain ⟨l,hl⟩ := h
    obtain ⟨v,hv⟩ := mem_mult.mp (hi l (hl.symm ▸ mult_mem p a))
    rw [hv,map_nsmul] at hl
    apply sub_eq_zero.mp
    rw [← ha,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨v,nsmul_right_injective hp.ne_zero hl⟩
  · intro x
    obtain ⟨a,rfl⟩ := i.range.mkQ_surjective x
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (hs a)
    obtain ⟨w,rfl⟩ := mem_mult.mp hz
    refine ⟨i.range.mkQ w,?_⟩
    change p • i.range.mkQ w = i.range.mkQ (y + p • w)
    have h0 : i.range.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [map_add,h0,zero_add,map_nsmul]

def UniqueDivision (A : Type) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun x : A => n • x)

theorem unique_of_primes (h : ∀ p : ℕ, p.Prime → Function.Bijective (fun x : A => p • x)) :
    UniqueDivision A := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun hn => (hn rfl).elim
  | one => intro; simp only [one_smul]; exact Function.bijective_id
  | prime p hp => exact fun _ => h p hp
  | mul a b ha hb =>
    intro hne
    obtain ⟨hne₁,hne₂⟩ := mul_ne_zero_iff.mp hne
    simp only [mul_smul]
    exact (ha hne₁).comp (hb hne₂)

theorem UniqueDivision.integer (h : UniqueDivision A) {n : ℤ} (hn : n ≠ 0) :
    Function.Bijective (fun x : A => n • x) := by
  have hb := h n.natAbs (Int.natAbs_ne_zero.mpr hn)
  rcases Int.natAbs_eq n with he|he
  · conv => arg 1; intro x; lhs; rw [he]
    simp only [natCast_zsmul]
    exact hb
  · conv => arg 1; intro x; lhs; rw [he]
    simp only [neg_smul,natCast_zsmul]
    exact neg_bijective.comp hb

theorem UniqueDivision.rational (h : UniqueDivision A) : Nonempty (Module ℚ A) := by
  let i : A →ₗ[ℤ] A := LinearMap.id
  have hL : IsLocalizedModule ℤ⁰ i := by
    refine ⟨fun x => ?_,fun y => ⟨(y,1),?_⟩,fun {x y} he => ⟨1,?_⟩⟩
    · rw [Module.End.isUnit_iff,Algebra.algebraMap_eq_smul_one]
      exact h.integer (nonZeroDivisors.coe_ne_zero x)
    · exact one_smul ℤ⁰ y
    · exact congrArg (fun z : A => (1 : ℤ⁰) • z) (show x = y from he)
  exact ⟨IsLocalizedModule.module ℤ⁰ i⟩

theorem countable_rat : Countable ℚ := by
  let f : ℤ × ℤ → ℚ := fun p => p.1 / (p.2 : ℚ)
  apply Function.Surjective.countable (f := f)
  intro x
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective ℤ x
  exact ⟨(a,b),h⟩

theorem quotient_equiv (h : UniqueDivision A) (ha : #A = continuum) :
    Nonempty (A ≃ₗ[ℤ] (Bits →₀ ℚ)) := by
  obtain ⟨m⟩ := h.rational
  let b := Module.Basis.ofVectorSpace ℚ A
  let I := ↥(Module.Basis.ofVectorSpaceIndex ℚ A)
  have he : #(I →₀ ℚ) = continuum := (mk_congr b.repr.toEquiv.symm).trans ha
  have hq : #ℚ ≤ ℵ₀ := mk_le_aleph0_iff.mpr countable_rat
  have hi : #I = continuum := by
    apply le_antisymm
    · exact (mk_le_of_injective b.injective).trans ha.le
    · by_contra! hlt
      exact (not_lt_of_ge he.ge) (lt_of_le_of_lt
        (finsupp_bound (le_max_left #I ℵ₀) (hq.trans (le_max_right #I ℵ₀)))
        (max_lt hlt uncountable))
  obtain ⟨e⟩ := Cardinal.eq.mp (show #I = #Bits from hi)
  exact ⟨(b.reindex e).repr.toAddEquiv.toIntLinearEquiv⟩

end Parafree.Pro.Homology.Simultaneous
