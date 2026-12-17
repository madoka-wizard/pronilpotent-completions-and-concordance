module

public import Parafree.DualGrowth
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Detecting invariant vectors by periodic characters

A Noetherian action separates a fixed vector from the image of a large
power of t - 1. Duality then produces a functional killed by a power of
the transpose. Sharp growth forces that functional to vanish on the
given vector, a contradiction.
-/

@[expose] public section

namespace Parafree.DualGrowth

open Filter

universe u v w

variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
  {R : Type w} [Ring R] [Module R M]

theorem dual_pow_eval (f : Module.End k M) (n : ℕ) (φ : Module.Dual k M) (x : M) :
    (f.dualMap ^ n) φ x = φ ((f ^ n) x) := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' f.dualMap, pow_succ f, Module.End.mul_apply, Module.End.mul_apply]
    exact ih (f x)

theorem injective_of_dual_growth (f : Module.End k M)
    [Finite (LinearMap.ker f.dualMap)]
    (hsep : ∀ x : M, f x = 0 → x ≠ 0 → ∃ n : ℕ, x ∉ LinearMap.range (f ^ n))
    {p : ℕ} (hp : 1 < p)
    (h : ∀ i : ℕ, Nat.card (LinearMap.ker (f.dualMap ^ (p ^ i))) =
      Nat.card (LinearMap.ker f.dualMap) ^ (p ^ i)) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  obtain ⟨n, hn⟩ := hsep x hx hne
  obtain ⟨φ, hφ, hφn⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have he : (f.dualMap ^ n) φ = 0 := by
    apply LinearMap.ext
    intro y
    rw [dual_pow_eval]
    have hm : φ ((f ^ n) y) ∈ (LinearMap.range (f ^ n)).map φ :=
      Submodule.mem_map.mpr ⟨_, LinearMap.mem_range_self _ _, rfl⟩
    rw [hφn, Submodule.mem_bot] at hm
    exact hm
  obtain ⟨ψ, hψ⟩ := mem_range_of_growth f.dualMap hp h he
  apply hφ
  rw [← hψ]
  change ψ (f x) = 0
  rw [hx, map_zero]

theorem pow_agree (f : Module.End k M) (g : Module.End R M)
    (he : ∀ x, f x = g x) (n : ℕ) (x : M) : (f ^ n) x = (g ^ n) x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, he]

theorem separated_of_noetherian [IsNoetherian R M]
    (f : Module.End k M) (g : Module.End R M) (he : ∀ x, f x = g x)
    (x : M) (hx : f x = 0) (hne : x ≠ 0) :
    ∃ n : ℕ, x ∉ LinearMap.range (f ^ n) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (Module.End.eventually_disjoint_ker_pow_range_pow g)
  refine ⟨m+1, fun h => ?_⟩
  have hk : x ∈ LinearMap.ker (g ^ (m+1)) := by
    rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, ← he, hx, map_zero]
  have hr : x ∈ LinearMap.range (g ^ (m+1)) := by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, (pow_agree f g he _ _).symm.trans hy⟩
  exact hne ((Submodule.disjoint_def.mp (hm _ (Nat.le_succ m))) x hk hr)

theorem injective_shift_sub_one [IsNoetherian R M] {p : ℕ} [Fact p.Prime] [CharP k p]
    (t : Module.End k M) (T : Module.End R M) (he : ∀ x, t x = T x)
    {b : ℕ} (hb : 0 < b)
    (h : ∀ i : ℕ, Nat.card (LinearMap.ker ((t ^ (p ^ i) - 1).dualMap)) = b ^ (p ^ i)) :
    Function.Injective (t - 1 : Module.End k M) := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact fun _ _ _ => Subsingleton.elim _ _
  let a := algebraMap k (Module.End k M)
  let _ : CharP (Module.End k M) p := ⟨fun n => by
    rw [← map_natCast a, map_eq_zero_iff a a.injective, CharP.cast_eq_zero_iff k p]⟩
  have h0 := h 0
  rw [pow_zero, pow_one, pow_one] at h0
  let _ := Nat.finite_of_card_ne_zero (h0.trans_ne hb.ne')
  apply injective_of_dual_growth (t - 1) (separated_of_noetherian _ (T - 1)
    (fun x => by simp [he])) (Fact.out : p.Prime).one_lt
  intro i
  have hd : (t - 1).dualMap ^ (p ^ i) = (t ^ (p ^ i) - 1).dualMap := by
    have hc : (t - 1) ^ (p ^ i) = t ^ (p ^ i) - 1 := by
      rw [sub_pow_char_pow_of_commute p i (Commute.one_right t), one_pow]
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    rw [dual_pow_eval, hc]
    rfl
  rw [hd, h, h0]

end Parafree.DualGrowth
