module

public import Parafree.HmlShift
import Lean.Elab.Tactic.Omega

/-!
# Localization of sequences and the countable exceptional line
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

open Polynomial
open scoped nonZeroDivisors

variable {k : Type} [Field k]

theorem initial_eval (q : k[X]) {x : Seq k} {n : ℕ} (h : Before x n) :
    ∀ j ≤ n, aeval (delay k) q x j = q.coeff 0 * x j := by
  induction q using Polynomial.recOnHorner with
  | M0 => intro j hj; simp
  | MC p a _ _ ih =>
    intro j hj
    rw [map_add,aeval_C,Algebra.algebraMap_eq_smul_one,LinearMap.add_apply,Pi.add_apply,ih j hj,
      coeff_add,coeff_C_zero,add_mul]
    rfl
  | MX p _ ih =>
    intro j hj
    rw [mul_comm,map_mul,aeval_X,Module.End.mul_apply,coeff_X_mul_zero,zero_mul]
    cases j with
    | zero => rfl
    | succ j => rw [delay_succ,ih j (by omega),h j hj,mul_zero]

theorem polynomial_inj (q : k[X]) (hq : q ≠ 0) : Function.Injective (aeval (delay k) q) := by
  classical
  induction q using Polynomial.recOnHorner with
  | M0 => contradiction
  | MC p a hp ha _ =>
    intro x y he
    have hz : aeval (delay k) (p + C a) (x-y) = 0 := by rw [map_sub,he,sub_self]
    by_contra hn
    have hne : ∃ i, (x-y) i ≠ 0 := by
      by_contra! h
      exact hn (sub_eq_zero.mp (funext h))
    have hb : Before (x-y) (Nat.find hne) := fun i hi => not_ne_iff.mp (Nat.find_min hne hi)
    have h := initial_eval (p+C a) hb _ le_rfl
    rw [hz,coeff_add,hp,zero_add,coeff_C_zero] at h
    exact mul_ne_zero ha (Nat.find_spec hne) h.symm
  | MX p hp ih =>
    rw [map_mul,aeval_X]
    exact (ih hp).comp delay_inj

theorem poly_countable (k : Type) [Field k] [Countable k] : Countable k[X] := by
  let f : (Σ n : ℕ, Fin n → k) → k[X] :=
    fun t => ∑ i ∈ Finset.range t.1, monomial i (if h : i < t.1 then t.2 ⟨i,h⟩ else 0)
  apply Function.Surjective.countable (f := f)
  intro p
  refine ⟨⟨p.natDegree+1,fun i => p.coeff i⟩,?_⟩
  apply Polynomial.ext
  intro i
  simp only [f,Polynomial.finsetSum_coeff,coeff_monomial]
  by_cases h : i < p.natDegree+1
  · simp [h,show ¬ p.natDegree < i by omega]
  · simp [h,coeff_eq_zero_of_natDegree_lt (p := p) (n := i) (by omega)]

abbrev RatK (k : Type) [Field k] := FractionRing k[X]

theorem rat_countable (k : Type) [Field k] [Countable k] : Countable (RatK k) := by
  have := poly_countable k
  let f : k[X] × k[X] → RatK k := fun p =>
    algebraMap k[X] (RatK k) p.1 / algebraMap k[X] (RatK k) p.2
  apply Function.Surjective.countable (f := f)
  intro a
  obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective k[X] a
  exact ⟨(x,y),he⟩

local instance delayModule : Module k[X] (Seq k) :=
  Module.compHom (Seq k) (aeval (delay k)).toRingHom

variable (k)

abbrev Space := LocalizedModule (k[X])⁰ (Seq k)

def entry : Seq k →+ Space k := (LocalizedModule.mkLinearMap (k[X])⁰ (Seq k)).toAddMonoidHom

theorem entry_injective : Function.Injective (entry k) := by
  intro x y he
  obtain ⟨q,hq⟩ := (IsLocalizedModule.eq_iff_exists (k[X])⁰
    (LocalizedModule.mkLinearMap (k[X])⁰ (Seq k))).mp he
  exact polynomial_inj q.val (nonZeroDivisors.coe_ne_zero q) hq

def speed : RatK k := algebraMap k[X] (RatK k) (1+X)

theorem speed_ne : speed k ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatK k))).mpr
  rw [add_comm]
  simpa only [map_one] using (Polynomial.X_add_C_ne_zero (1 : k))

theorem entry_shift (x : Seq k) : entry k (shift k x) = speed k • entry k x := by
  let e := LocalizedModule.mkLinearMap (k[X])⁰ (Seq k)
  have he : shift k x = (1+X : k[X]) • x := by
    change _ = (aeval (delay k) (1+X)) x
    rw [map_add,map_one,aeval_X]
    rfl
  change e (shift k x) = algebraMap k[X] (RatK k) (1+X) • e x
  rw [he,map_smul,IsScalarTower.algebraMap_smul]

end Parafree.Pro.Homology.Lamp
