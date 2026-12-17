module

public import Parafree.RelativeIdeal

/-!
# Right translation on cosets and lack of invariant finite sums
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u v

open scoped MonoidAlgebra

variable {G : Type u} [Group G] {K H : Subgroup G}

/-- A generator of H/K and the properties used of a cyclic extension.
Neither K nor H has to be normal in the ambient group. -/
structure Step (K H : Subgroup G) where
  le : K ≤ H
  t : G
  ht : t ∈ H
  normalize : ∀ x : G, t⁻¹ * x * t ∈ K ↔ x ∈ K
  independent : ∀ n m : ℕ, (t ^ n)⁻¹ * t ^ m ∈ K → n = m
  generates : ∀ x ∈ H, ∃ l ∈ K, ∃ n : ℤ, x = l * t ^ n

namespace Step

variable (s : Step K H)

def conjugate : K →* K where
  toFun x := ⟨s.t⁻¹ * x.val * s.t, (s.normalize x.val).mpr x.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

def right (q : G ⧸ K) : G ⧸ K := QuotientGroup.mk (q.out * s.t)

theorem right_eq_iff (x y : G) :
    (QuotientGroup.mk (x * s.t) : G ⧸ K) = QuotientGroup.mk (y * s.t) ↔
      (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk y := by
  rw [QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev]
  simpa only [mul_assoc] using s.normalize (x⁻¹ * y)

@[simp] theorem right_mk (g : G) :
    s.right (QuotientGroup.mk g) = QuotientGroup.mk (g * s.t) :=
  (s.right_eq_iff _ _).mpr (QuotientGroup.out_eq' _)

theorem right_injective : Function.Injective s.right := by
  intro x y he
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
  exact (s.right_eq_iff _ _).mp he

variable (k : Type v) [CommRing k]

theorem proj_translate (x : k[G]) :
    proj k K (x * unitVec k s.t) = Finsupp.mapDomain s.right (proj k K x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change proj k K (unitVec k g * unitVec k s.t) = Finsupp.mapDomain s.right
      (proj k K (unitVec k g))
    rw [← unitVec_mul, proj_unitVec, proj_unitVec, Finsupp.mapDomain_single, right_mk]
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, Finsupp.mapDomain_add]
  | smul a x hx =>
    rw [smul_mul_assoc, map_smul, hx, map_smul, Finsupp.mapDomain_smul]

theorem no_fixed_sum (v : (G ⧸ K) →₀ k) (h : Finsupp.mapDomain s.right v = v) :
    v = 0 := by
  have hv (q : G ⧸ K) : v (s.right q) = v q := by
    exact (DFunLike.congr_fun h (s.right q)).symm.trans
      (Finsupp.mapDomain_apply s.right_injective v q)
  apply Finsupp.ext
  intro q
  change v q = 0
  by_contra hn
  let f (n : ℕ) : G ⧸ K := QuotientGroup.mk (q.out * s.t ^ n)
  have he (n : ℕ) : v (f n) = v q := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have hr : f (n + 1) = s.right (f n) := by simp [f, pow_succ, mul_assoc]
      rw [hr, hv, ih]
  let g (n : ℕ) : v.support := ⟨f n, Finsupp.mem_support_iff.mpr ((he n).trans_ne hn)⟩
  have hg : Function.Injective g := by
    intro n m hnm
    have hh : f n = f m := congrArg Subtype.val hnm
    apply s.independent
    simpa [f, mul_assoc] using QuotientGroup.eq.mp hh
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)) (Finite.of_injective _ hg)

theorem translate_ideal {x : k[G]} (h : x ∈ ideal k K) :
    x * unitVec k s.t ∈ ideal k K := by
  rw [mem_ideal_iff, s.proj_translate, proj_zero k h, Finsupp.mapDomain_zero]

theorem cancel_difference {x : k[G]} (h : x * difference k s.t ∈ ideal k K) :
    x ∈ ideal k K := by
  rw [difference, mul_sub, mul_one, mem_ideal_iff, map_sub, s.proj_translate,
    sub_eq_zero] at h
  exact (mem_ideal_iff k K x).mpr (s.no_fixed_sum k _ h)

def onIdeal : ideal k K →ₗ[k[G]] ideal k K where
  toFun x := ⟨x.val * unitVec k s.t, s.translate_ideal k x.property⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (mul_assoc _ _ _)

theorem onIdeal_delta (x : K) :
    s.onIdeal k (delta k K x) = unitVec k s.t • delta k K (s.conjugate x) := by
  apply Subtype.ext
  change (unitVec k x.val - 1) * unitVec k s.t =
    unitVec k s.t * (unitVec k (s.t⁻¹ * x.val * s.t) - 1)
  rw [sub_mul, one_mul, mul_sub, mul_one, ← unitVec_mul, ← unitVec_mul,
    ← mul_assoc s.t, mul_inv_cancel_left]

end Step

end Parafree.Relative
