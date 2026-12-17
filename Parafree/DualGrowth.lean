module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Prime.Defs
import Lean.Elab.Tactic.Omega

/-!
# Sharp growth of kernels of powers of an operator

No finite-dimensionality is assumed for the ambient space. The equality
case for an unbounded sequence of powers forces every generalized zero
eigenvector to be in the image of the operator.
-/

@[expose] public section

namespace Parafree.DualGrowth

universe u v

variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
  (f : Module.End k M)

/-- Record the image under f and the difference from a chosen preimage. -/
noncomputable def splitKer (n : ℕ) :
    LinearMap.ker (f ^ (n + 1)) → LinearMap.ker (f ^ n) × LinearMap.ker f :=
  fun x =>
    (⟨f x, by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ]
      exact x.property⟩,
    ⟨x.val - Function.invFun f (f x), by
      rw [LinearMap.mem_ker, map_sub, Function.apply_invFun_apply (f := f), sub_self]⟩)

theorem splitKer_injective (n : ℕ) : Function.Injective (splitKer f n) := by
  intro x y he
  have ha : f x = f y := congrArg (fun z => z.1.val) he
  have hb : x.val - Function.invFun f (f x) = y.val - Function.invFun f (f y) :=
    congrArg (fun z => z.2.val) he
  rw [ha] at hb
  exact Subtype.ext (sub_left_inj.mp hb)

theorem ker_pow_bound [Finite (LinearMap.ker f)] (n : ℕ) :
    Finite (LinearMap.ker (f ^ n)) ∧
      Nat.card (LinearMap.ker (f ^ n)) ≤ Nat.card (LinearMap.ker f) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have hs : Subsingleton (LinearMap.ker (1 : Module.End k M)) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      exact (show x.val = 0 from x.property).trans (show y.val = 0 from y.property).symm
    exact ⟨inferInstance, (Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩).le⟩
  | succ n ih =>
    obtain ⟨hfin, hb⟩ := ih
    refine ⟨Finite.of_injective _ (splitKer_injective f n),
      (Nat.card_le_card_of_injective _ (splitKer_injective f n)).trans ?_⟩
    rw [Nat.card_prod, pow_succ]
    exact Nat.mul_le_mul_right _ hb

theorem mem_range_of_sharp [Finite (LinearMap.ker f)] (n : ℕ)
    (he : Nat.card (LinearMap.ker (f ^ (n + 1))) = Nat.card (LinearMap.ker f) ^ (n + 1))
    {x : M} (hx : (f ^ n) x = 0) : x ∈ LinearMap.range f := by
  obtain ⟨hfin, hb⟩ := ker_pow_bound f n
  have hcard : Nat.card (LinearMap.ker (f ^ n) × LinearMap.ker f) ≤
      Nat.card (LinearMap.ker (f ^ (n + 1))) := by
    rw [Nat.card_prod, he, pow_succ]
    exact Nat.mul_le_mul_right _ hb
  obtain ⟨y, hy⟩ := ((splitKer_injective f n).bijective_of_nat_card_le hcard).2
    (⟨x, hx⟩, 0)
  exact ⟨y.val, congrArg (fun z => z.1.val) hy⟩

theorem mem_range_of_growth [Finite (LinearMap.ker f)] {p : ℕ} (hp : 1 < p)
    (h : ∀ i : ℕ, Nat.card (LinearMap.ker (f ^ (p ^ i))) =
      Nat.card (LinearMap.ker f) ^ (p ^ i))
    {x : M} {m : ℕ} (hx : (f ^ m) x = 0) : x ∈ LinearMap.range f := by
  have hlt : m < p ^ m := Nat.lt_pow_self hp
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ p ^ m from hlt)
  have he : p ^ m = n + m + 1 := hn.trans (by omega)
  apply mem_range_of_sharp f (n + m)
  · rw [← he]
    exact h m
  · rw [pow_add, Module.End.mul_apply, hx, map_zero]

end Parafree.DualGrowth
