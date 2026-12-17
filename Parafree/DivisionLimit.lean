module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Congruence.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
# A sequential ultraproduct of division rings
-/

@[expose] public section

namespace Parafree.Fractions

universe u


open Filter

noncomputable abbrev along := (Filter.hyperfilter ℕ).toFilter

variable (R : ℕ → Type u) [∀ i, DivisionRing (R i)]

def sequenceCon : RingCon (∀ i, R i) where
  r x y := ∀ᶠ i in along, x i = y i
  iseqv := by
    refine ⟨fun _ => Eventually.of_forall (fun _ => rfl),?_,?_⟩
    · intro x y he
      exact he.mono (fun _ h => h.symm)
    intro x y z he he'
    exact (he.and he').mono (fun _ h => h.1.trans h.2)
  add' := fun h k => (h.and k).mono (fun _ e => congrArg₂ (· + ·) e.1 e.2)
  mul' := fun h k => (h.and k).mono (fun _ e => congrArg₂ (· * ·) e.1 e.2)

structure Limit (R : ℕ → Type u) [∀ i, DivisionRing (R i)] where
  D : Type u
  [division : DivisionRing D]
  out : (∀ i, R i) →+* D
  onto : Function.Surjective out
  eq : ∀ x y, out x = out y ↔ ∀ᶠ i in along, x i = y i

attribute [instance] Limit.division

theorem limit_exists : Nonempty (Limit R) := by
  classical
  let c := sequenceCon R
  let A := c.Quotient
  let L : (∀ i, R i) →+* A := c.mk'
  have he (x y) : L x = L y ↔ ∀ᶠ i in along, x i = y i := c.eq
  have hn : (0 : A) ≠ 1 := by
    intro h
    obtain ⟨i,hi⟩ := ((he 0 1).mp (by rwa [map_zero,map_one])).exists
    exact zero_ne_one hi
  have hv (a : A) : ∃ b : A, (a = 0 → b = 0) ∧ (a ≠ 0 → a*b = 1) := by
    obtain ⟨x,rfl⟩ := c.mk'_surjective a
    refine ⟨L (fun i => (x i)⁻¹),?_,?_⟩
    · change L x = 0 → _
      rw [← L.map_zero,he,he]
      exact fun h => h.mono (fun i hi => by change (x i)⁻¹ = 0; rw [hi]; exact inv_zero)
    change L x ≠ 0 → L x * _ = 1
    rw [← L.map_zero,ne_eq,he,← map_mul,← L.map_one,he]
    intro h
    exact (Ultrafilter.eventually_not.mpr h).mono (fun _ hi => mul_inv_cancel₀ hi)
  choose inv hi hi' using hv
  let _ : Inv A := ⟨inv⟩
  let _ : GroupWithZero A :=
    { (inferInstance : MonoidWithZero A), (inferInstance : Inv A) with
      exists_pair_ne := ⟨0,1,hn⟩
      inv_zero := hi 0 rfl
      mul_inv_cancel := hi' }
  let _ : DivisionRing A :=
    { (inferInstance : Ring A), (inferInstance : GroupWithZero A) with
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  exact ⟨⟨A,L,c.mk'_surjective,he⟩⟩

namespace Limit

variable {R} (L : Limit R)

theorem eq_zero (x) : L.out x = 0 ↔ ∀ᶠ i in along, x i = 0 := by
  rw [← L.out.map_zero,L.eq]
  rfl

theorem ne_zero (x) : L.out x ≠ 0 ↔ ∀ᶠ i in along, x i ≠ 0 := by
  rw [ne_eq,L.eq_zero,← Ultrafilter.eventually_not]

theorem inv (x : ∀ i, R i) : L.out (fun i => (x i)⁻¹) = (L.out x)⁻¹ := by
  by_cases hx : L.out x = 0
  · rw [hx,inv_zero,L.eq_zero]
    exact ((L.eq_zero _).mp hx).mono (fun _ h => by rw [h,inv_zero])
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,← L.out.map_one,L.eq]
  exact ((L.ne_zero _).mp hx).mono (fun _ h => inv_mul_cancel₀ h)

end Limit

end Parafree.Fractions
