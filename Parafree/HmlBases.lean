module

public import Parafree.HmlReduction
import Lean.Elab.Tactic.Omega

/-!
# A single integral system of bases for all finite moduli
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Finsupp Family Surface

variable {ι A : Type} [AddCommGroup A] {m : ℕ}

theorem divide_rational (hm : m ≠ 0) (v : ι →₀ ℚ) : ∃ w, v = m • w := by
  refine ⟨(m : ℚ)⁻¹ • v,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm),one_smul]

variable {B : Type} [AddCommGroup B] {i : B →+ A} {q : A →+ (ι →₀ ℚ)}

theorem exact_pure (hi : Function.Injective i) (he : Function.Exact i q)
    (hm : m ≠ 0) {x : B} (hx : ∃ a, i x = m • a) : ∃ w, x = m • w := by
  obtain ⟨a,ha⟩ := hx
  have hq : q a = 0 := by
    apply nsmul_right_injective hm
    change m • q a = m • (0 : ι →₀ ℚ)
    rw [← map_nsmul,← ha,(he _).mpr ⟨x,rfl⟩,smul_zero]
  obtain ⟨y,rfl⟩ := (he _).mp hq
  exact ⟨y,hi (ha.trans (map_nsmul i m y).symm)⟩

theorem exact_full (he : Function.Exact i q) (hs : Function.Surjective q)
    (hm : m ≠ 0) (a : A) : ∃ x b, a - i x = m • b := by
  obtain ⟨v,hv⟩ := divide_rational hm (q a)
  obtain ⟨b,rfl⟩ := hs v
  obtain ⟨x,hx⟩ := (he (a - m • b)).mp (by rw [map_sub,map_nsmul,hv,sub_self])
  exact ⟨x,b,by rw [hx,sub_sub_cancel]⟩

def cast (m : ℕ) : (ι →₀ ℤ) →+ (ι →₀ ZMod m) :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom (ZMod m)).toAddMonoidHom

theorem cast_surj (m : ℕ) : Function.Surjective (cast (ι := ι) m) :=
  Finsupp.mapRange_surjective _ (Int.cast_zero (R := ZMod m)) ZMod.intCast_surjective

theorem cast_single (s : ι) (n : ℤ) : cast m (single s n) = single s (n : ZMod m) :=
  Finsupp.mapRange_single (hf := (Int.castRingHom (ZMod m)).toAddMonoidHom.map_zero)

theorem cast_multiple (m : ℕ) (x : ι →₀ ℤ) : cast m (m • x) = 0 := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod m),ZMod.natCast_self,zero_smul]

variable {W : Type} [AddCommGroup W] [Module (ZMod m) W]
  (l : (ι →₀ ℤ) →+ W)

def descended : (ι →₀ ZMod m) →ₗ[ZMod m] W :=
  linearCombination (ZMod m) fun s => l (single s 1)

theorem descended_cast (x : ι →₀ ℤ) : descended (m := m) l (cast m x) = l x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single s n =>
    rw [cast_single,descended,linearCombination_single,Int.cast_smul_eq_zsmul,← map_zsmul,
      smul_single]
    simp

variable {l}

theorem basis_of_reduction (hm : m ≠ 0) {i : (ι →₀ ℤ) →+ A}
    (hi : Function.Injective i) (he : Function.Exact i q) (hs : Function.Surjective q)
    (r : A →+ W) (hr : Function.Surjective r)
    (hk : ∀ a, r a = 0 ↔ ∃ b, a = m • b) :
    ∃ b : Module.Basis ι (ZMod m) W, ∀ s, b s = r (i (single s 1)) := by
  let f := descended (m := m) (r.comp i)
  have hc (x : ι →₀ ℤ) : f (cast m x) = r (i x) := descended_cast (r.comp i) x
  have hf : Function.Bijective f := by
    constructor
    · intro x y heq
      obtain ⟨z,hz⟩ := cast_surj m (x-y)
      have h : r (i z) = 0 := by rw [← hc,hz,map_sub,heq,sub_self]
      obtain ⟨w,rfl⟩ := exact_pure hi he hm ((hk _).mp h)
      exact sub_eq_zero.mp (hz.symm.trans (cast_multiple m w))
    · intro y
      obtain ⟨a,rfl⟩ := hr y
      obtain ⟨x,b,hb⟩ := exact_full he hs hm a
      have h : r (a - i x) = 0 := (hk _).mpr ⟨b,hb⟩
      rw [map_sub,sub_eq_zero] at h
      exact ⟨cast m x,(hc x).trans h.symm⟩
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective f hf).symm,fun s => ?_⟩
  change f (single s 1) = _
  simpa only [cast_single,Int.cast_one] using hc (single s 1)

/-- The same integral classes work at every modulus. -/
theorem simultaneous (α : Type) [Finite α] [Nontrivial α] :
    ∃ (i : (Bits →₀ ℤ) →+ second ℤ (P α)) (q : second ℤ (P α) →+ (Bits →₀ ℚ)),
      Function.Injective i ∧ Function.Exact i q ∧ Function.Surjective q ∧
        ∀ m : ℕ, 2 ≤ m → ∃ b : Module.Basis Bits (ZMod m) (second (ZMod m) (P α)),
          ∀ s, b s = reduce m (P α) (i (single s 1)) := by
  let _ := Coeff.ab_free α
  obtain ⟨i,q,hi,he,hs⟩ := integral α
  refine ⟨i.toAddMonoidHom,q.toAddMonoidHom,hi,he,hs,fun m hm => ?_⟩
  exact basis_of_reduction (m := m) (by omega) (i := i.toAddMonoidHom) (q := q.toAddMonoidHom)
    hi he hs _ (reduce_surj m (P α)) (reduce_zero m (P α))

end Parafree.Pro.Homology.Simultaneous
