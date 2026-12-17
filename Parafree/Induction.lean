module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Induction of a faithful representation from a subgroup

Cosets need not form a quotient group. We use one left representative of
each coset and a nonzero vector to detect the permutation of the summands.
This part of the proof does not need finite index.
-/

@[expose] public section

namespace Parafree.Induction

universe u v w

variable {G : Type u} [Group G] {R : Type v} [CommRing R]
  {V : Type w} [AddCommGroup V] [Module R V]
  {H : Subgroup G}

noncomputable def factor (H : Subgroup G) (g : G) (q : G ⧸ H) : H :=
  ⟨q.out⁻¹ * g * (g⁻¹ • q).out, by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
      MulAction.Quotient.mk_smul_out, smul_inv_smul]⟩

@[simp] theorem factor_one (q : G ⧸ H) : factor H 1 q = 1 := by
  apply Subtype.ext
  simp [factor]

theorem factor_mul (g h : G) (q : G ⧸ H) :
    factor H (g * h) q = factor H g q * factor H h (g⁻¹ • q) := by
  apply Subtype.ext
  simp [factor, mul_assoc, mul_smul]

variable (ρ : H →* Module.End R V)

noncomputable def induced : G →* Module.End R (G ⧸ H → V) where
  toFun g :=
    { toFun := fun f q => ρ (factor H g q) (f (g⁻¹ • q))
      map_add' := by intro f h; funext q; simp only [Pi.add_apply, map_add]
      map_smul' := by intro a f; funext q; simp }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext q
    change ρ (factor H 1 q) (f ((1 : G)⁻¹ • q)) = f q
    rw [factor_one, map_one, inv_one, one_smul]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext q
    change ρ (factor H (g * h) q) (f ((g * h)⁻¹ • q)) =
      ρ (factor H g q) (ρ (factor H h (g⁻¹ • q)) (f (h⁻¹ • g⁻¹ • q)))
    rw [factor_mul, map_mul, mul_inv_rev, mul_smul]
    rfl

theorem induced_apply (g : G) (f : G ⧸ H → V) (q : G ⧸ H) :
    induced ρ g f q = ρ (factor H g q) (f (g⁻¹ • q)) := rfl

theorem induced_injective [Nontrivial V] (hρ : Function.Injective ρ) :
    Function.Injective (induced ρ) := by
  classical
  have trivial (g : G) (hg : induced ρ g = 1) : g = 1 := by
    let q : G ⧸ H := QuotientGroup.mk (1 : G)
    have hq : g⁻¹ • q = q := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      let f (z : G ⧸ H) := if z = q then v else 0
      by_contra hne
      have hh := induced_apply ρ g f q
      rw [hg, show (1 : Module.End R (G ⧸ H → V)) f = f from rfl,
        show f (g⁻¹ • q) = 0 from if_neg hne, map_zero, show f q = v from if_pos rfl] at hh
      exact hv hh
    have hc : factor H g q = 1 := by
      apply hρ
      rw [map_one]
      apply LinearMap.ext
      intro v
      exact (induced_apply ρ g (fun _ => v) q).symm.trans (by rw [hg]; rfl)
    have he := congrArg Subtype.val hc
    change q.out⁻¹ * g * (g⁻¹ • q).out = 1 at he
    rw [hq, mul_assoc, inv_mul_eq_one] at he
    exact (mul_right_cancel (he.symm.trans (one_mul q.out).symm))
  intro g h he
  apply mul_inv_eq_one.mp
  apply trivial
  rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]

end Parafree.Induction
