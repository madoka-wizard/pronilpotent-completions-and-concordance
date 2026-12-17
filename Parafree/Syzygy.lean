module

public import Parafree.OrbitShift
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Prod

/-!
# An exact sequence for the two relative ideals

Write A = k[G] and I(L) for A I_L. For K ≤ H with infinite cyclic
quotient and generator t, the maps in
  0 → I(K) → I(K) × A → I(H) → 0
are x ↦ (x(t-1), -x) and (y,z) ↦ y + z(t-1). The projection of the
first map to its first coordinate is the shift minus the identity.
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative.Step

universe u v

open scoped MonoidAlgebra

variable {G : Type u} [Group G] {K H : Subgroup G} (s : Step K H)
  (k : Type v) [CommRing k]

def relation : ideal k K →ₗ[k[G]] (ideal k K × k[G]) :=
  (s.onIdeal k - LinearMap.id).prod (-(ideal k K).subtype)

theorem relation_fst (x : ideal k K) :
    (s.relation k x).1 = s.onIdeal k x - x := rfl

theorem relation_fst_val (x : ideal k K) :
    (s.relation k x).1.val = x.val * difference k s.t := by
  change x.val * unitVec k s.t - x.val = x.val * (unitVec k s.t - 1)
  rw [mul_sub, mul_one]

theorem relation_snd (x : ideal k K) : (s.relation k x).2 = -x.val := rfl

theorem relation_injective : Function.Injective (s.relation k) := by
  intro x y he
  exact Subtype.ext (neg_injective (congrArg Prod.snd he))

def present : (ideal k K × k[G]) →ₗ[k[G]] ideal k H where
  toFun x := ⟨x.1.val + x.2 * difference k s.t,
    (ideal k H).add_mem (ideal_le k s.le x.1.property)
      (ideal_mul k x.2 (mem_ideal k s.ht))⟩
  map_add' x y := by
    apply Subtype.ext
    change x.1.val + y.1.val + (x.2 + y.2) * difference k s.t =
      x.1.val + x.2 * difference k s.t + (y.1.val + y.2 * difference k s.t)
    rw [add_mul, add_add_add_comm]
  map_smul' r x := by
    apply Subtype.ext
    change r * x.1.val + r * x.2 * difference k s.t =
      r * (x.1.val + x.2 * difference k s.t)
    rw [mul_add, mul_assoc]

theorem present_val (x : ideal k K × k[G]) :
    (s.present k x).val = x.1.val + x.2 * difference k s.t := rfl

theorem present_relation (x : ideal k K) : s.present k (s.relation k x) = 0 := by
  apply Subtype.ext
  rw [s.present_val, s.relation_fst_val, s.relation_snd, neg_mul, add_neg_cancel]
  rfl

theorem exact : Function.Exact (s.relation k) (s.present k) := by
  intro x
  constructor
  · intro hx
    have hz : x.1.val + x.2 * difference k s.t = 0 := congrArg Subtype.val hx
    have hd : x.2 * difference k s.t = -x.1.val := eq_neg_of_add_eq_zero_right hz
    have hm : x.2 ∈ ideal k K := s.cancel_difference k
      (hd.symm ▸ (ideal k K).neg_mem x.1.property)
    refine ⟨⟨-x.2, (ideal k K).neg_mem hm⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [s.relation_fst_val]
      change -x.2 * difference k s.t = x.1.val
      rw [neg_mul, hd, neg_neg]
    · rw [s.relation_snd]
      exact neg_neg _
  · rintro ⟨y, rfl⟩
    exact s.present_relation k y

theorem present_surjective : Function.Surjective (s.present k) := by
  let P := LinearMap.range ((ideal k H).subtype.comp (s.present k))
  have ht : difference k s.t ∈ P :=
    ⟨(0, 1), by
      change 0 + 1 * difference k s.t = difference k s.t
      rw [one_mul, zero_add]⟩
  have addStep (a b : G) (ha : difference k a ∈ P) (hb : difference k b ∈ P) :
      difference k (a * b) ∈ P := by
    rw [difference_mul]
    exact P.add_mem ha (P.smul_mem _ hb)
  have hz : difference k (1 : G) = 0 := by rw [difference, unitVec_one, sub_self]
  have hi : difference k s.t⁻¹ ∈ P := by
    have he := difference_mul k s.t⁻¹ s.t
    rw [inv_mul_cancel, hz] at he
    rw [eq_neg_of_add_eq_zero_left he.symm]
    exact P.neg_mem (P.smul_mem _ ht)
  have hp (n : ℤ) : difference k (s.t ^ n) ∈ P := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, hz]; exact P.zero_mem
    | succ n ih => rw [zpow_add, zpow_one]; exact addStep _ _ ih ht
    | pred n ih => rw [zpow_sub, zpow_one]; exact addStep _ _ ih hi
  have hall : ideal k H ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨l, hl, n, rfl⟩ := s.generates g hg
    apply addStep _ _ _ (hp n)
    exact ⟨(delta k K ⟨l,hl⟩, 0), by
      change difference k l + 0 * difference k s.t = _
      rw [zero_mul, add_zero]⟩
  intro x
  obtain ⟨y,hy⟩ := hall x.property
  exact ⟨y, Subtype.ext hy⟩

end Parafree.Relative.Step
