module

public import Parafree.HmlAdicCentralIso
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Parafree.HmlBarGeneration
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A copy of the binary sequences in the additive group of p-adic integers
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

variable [hp : Fact p.Prime]

def digitsSum (p : ℕ) (s : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digitsSum p s n + if n ∈ s then p^n else 0

theorem prefix_lt (s : Set ℕ) (i : ℕ) : digitsSum p s i < p^i := by
  induction i with
  | zero => simp [digitsSum]
  | succ i ih =>
    have hh := Nat.mul_le_mul_left (p^i) hp.out.two_le
    rw [digitsSum,pow_succ]
    split <;> omega

theorem compatible (p : ℕ) (s : Set ℕ) (i j : ℕ) (h : i ≤ j) :
    digitsSum p s j ≡ digitsSum p s i [MOD p^i] := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ j hij ih =>
    have hj : digitsSum p s (j+1) ≡ digitsSum p s j [MOD p^j] := by
      rw [digitsSum]
      split <;> simp [Nat.ModEq]
    exact (hj.of_dvd (pow_dvd_pow _ hij)).trans ih

def encode (p : ℕ) [Fact p.Prime] (s : Set ℕ) : Zp p :=
  (of_residues (p := p) (digitsSum p s) (compatible p s)).choose

theorem encode_digit (s : Set ℕ) (i : ℕ) : digit (encode p s) i = digitsSum p s i :=
  ((of_residues (p := p) (digitsSum p s) (compatible p s)).choose_spec i).eq_of_lt_of_lt
    (ZMod.val_lt _) (prefix_lt s i)

theorem encode_injective : Function.Injective (encode p) := by
  intro s t h
  have he (i : ℕ) : digitsSum p s i = digitsSum p t i := by
    rw [← encode_digit,← encode_digit,h]
  ext i
  have hh := he (i+1)
  rw [digitsSum,digitsSum,he i] at hh
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht,hp.out.ne_zero] at hh ⊢

theorem uncountable : ¬ Countable (Zp p) := by
  intro h
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Zp p)
  exact Function.cantor_injective _ (hf.comp encode_injective)

end Parafree.Adic.Lattice

end

/-!
## Independent elements after rationalization
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

abbrev Rational (p : ℕ) := ℚ ⊗[ℤ] Zp p
abbrev rational (p : ℕ) : Zp p →ₗ[ℤ] Rational p := TensorProduct.mk ℤ ℚ (Zp p) 1

variable [hp : Fact p.Prime]

theorem rational_injective : Function.Injective (rational p) := by
  let _ : IsAddTorsionFree (Zp p) := ⟨fun d hd => mul_injective d hd⟩
  apply (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ (Zp p) 1)).mpr
  intro c
  have hc : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  exact zsmul_right_injective hc

theorem outside (v : Fin n → Rational p) :
    ∃ z : Zp p, rational p z ∉ Submodule.span ℚ (Set.range v) := by
  by_contra! h
  have hh (z : Zp p) : ∃ f : Fin n → ℚ, Fintype.linearCombination ℚ v f = rational p z := by
    have hu := h z
    rw [← Fintype.range_linearCombination] at hu
    exact hu
  choose f hf using hh
  have hi : Function.Injective f := by
    intro x y he
    apply rational_injective
    rw [← hf,← hf,he]
  have hs : Function.Surjective (fun a : ℤ × ℕ => (a.1 : ℚ) / a.2) :=
    fun r => ⟨(r.num,r.den),r.num_div_den⟩
  let _ := hs.countable
  exact uncountable (p := p) hi.countable

theorem independent (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ v : Fin n → Zp p, LinearIndependent ℚ (rational p ∘ v) := by
  induction n with
  | zero => exact ⟨0,linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨z,hz⟩ := outside (rational p ∘ v)
    refine ⟨Fin.cons z v,?_⟩
    rw [show rational p ∘ Fin.cons z v = Fin.cons (rational p z) (rational p ∘ v) from by
      funext i;refine Fin.cases ?_ (fun j => ?_) i <;> rfl]
    exact hv.finCons hz

omit hp in
theorem dual {v : Fin n → Zp p} (hv : LinearIndependent ℚ (rational p ∘ v)) :
    ∃ f : Zp p →+ (Fin n → ℚ), ∀ i, f (v i) = Pi.single i 1 := by
  let u := Fintype.linearCombination ℚ (rational p ∘ v)
  obtain ⟨g,hg⟩ := u.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  refine ⟨g.toAddMonoidHom.comp (rational p).toAddMonoidHom,fun i => ?_⟩
  have he := DFunLike.congr_fun hg (Pi.single i 1)
  rw [LinearMap.comp_apply,LinearMap.id_apply] at he
  unfold u at he
  rw [Fintype.linearCombination_apply_single,one_smul] at he
  exact he

end Parafree.Adic.Lattice

end

/-!
## Embedded free abelian groups of every finite rank
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

variable [hp : Fact p.Prime]

def lattice (v : Fin n → Zp p) : (Fin n → ℤ) →+ Zp p :=
  (Fintype.linearCombination ℤ v).toAddMonoidHom

omit hp in
theorem lattice_injective {v : Fin n → Zp p} (hv : LinearIndependent ℚ (rational p ∘ v)) :
    Function.Injective (lattice v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he := congrArg (rational p) hx
  change rational p (Fintype.linearCombination ℤ v x) = rational p 0 at he
  rw [map_zero,Fintype.linearCombination_apply,map_sum] at he
  have hz : (∑ i, (x i : ℚ) • (rational p ∘ v) i) = 0 := by
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,Int.cast_smul_eq_zsmul]
    rfl
  funext i
  change x i = 0
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero]
  exact (Fintype.linearIndependent_iff.mp hv) _ hz i

theorem inside_adic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ f : Multiplicative (Fin n → ℤ) →* Multiplicative (Zp p), Function.Injective f := by
  obtain ⟨v,hv⟩ := independent p n
  exact ⟨AddMonoidHom.toMultiplicative (lattice v),fun _ _ h =>
    Multiplicative.toAdd.injective (lattice_injective hv (congrArg Multiplicative.toAdd h))⟩

theorem inside_free {x : Limit.Free α p} (hx : x ≠ 1) (n : ℕ) :
    ∃ U : Subgroup (Limit.Free α p), Nonempty (U ≃* Multiplicative (Fin n → ℤ)) := by
  obtain ⟨f,hf⟩ := inside_adic p n
  let g := (Limit.exponent x).comp f
  have hg : Function.Injective g := (Limit.exponent_injective hx).comp hf
  let e := (MulEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => hg (congrArg Subtype.val h),g.rangeRestrict_surjective⟩).symm
  exact ⟨g.range,⟨e⟩⟩

end Parafree.Adic.Lattice

end
