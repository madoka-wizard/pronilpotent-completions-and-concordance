module

public import Parafree.IdealCoinvariants
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Coprime descent for actual group ring modules

Each transfer is linear over the group ring and its composite with the
augmentation is multiplication by the index. The subgroups may be
non-normal. The coefficient ring need not have characteristic zero.
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u v w

open scoped MonoidAlgebra

variable (k : Type v) [CommRing k] (G : Type u) [Group G]

/-- The trivial module, kept separate from k with its other actions. -/
def Base (k : Type v) (_G : Type u) := k

instance : AddCommGroup (Base k G) := inferInstanceAs (AddCommGroup k)

instance : Module k[G] (Base k G) := Module.compHom k (augmentation k G)

def toBase : k[G] →ₗ[k[G]] Base k G where
  toFun := augmentation k G
  map_add' := map_add _
  map_smul' a b := map_mul (augmentation k G) a b

def baseOne : Base k G := (1 : k)

theorem toBase_unitVec (g : G) : toBase k G (unitVec k g) = baseOne k G :=
  augmentation_unitVec k g

theorem aug_coeff (c : k) : augmentation k G (algebraMap k k[G] c) = c :=
  (MonoidAlgebra.lift k k G (1 : G →* k)).commutes c

theorem toBase_surjective : Function.Surjective (toBase k G) := by
  intro x
  exact ⟨algebraMap k k[G] (show k from x), aug_coeff k G _⟩

variable {G} (L : Subgroup G)

theorem ideal_le_base : ideal k L ≤ LinearMap.ker (toBase k G) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g, _, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, difference, map_sub, toBase_unitVec]
  exact sub_eq_zero.mpr (map_one (augmentation k G)).symm

def aug : Perm k L →ₗ[k[G]] Base k G :=
  (ideal k L).liftQ (toBase k G) (ideal_le_base k L)

theorem aug_coset (x : G) : aug k L (coset k L x) = baseOne k G :=
  toBase_unitVec _ _ _

theorem smul_coset (g x : G) : unitVec k g • coset k L x = coset k L (g * x) := by
  rw [coset, coset, unitVec_mul, ← map_smul]
  rfl

theorem invariant_smul {M : Type w} [AddCommGroup M] [Module k[G] M]
    (x : M) (hx : ∀ g : G, unitVec k g • x = x) (a : k[G]) :
    a • x = algebraMap k k[G] (augmentation k G a) • x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change unitVec k g • x = algebraMap k k[G] (augmentation k G (unitVec k g)) • x
    rw [hx, augmentation_unitVec, map_one, one_smul]
  | add a b ha hb => rw [map_add, map_add, add_smul, add_smul, ha, hb]
  | smul c a ha =>
    rw [Algebra.smul_def, map_mul, aug_coeff, map_mul, mul_smul, mul_smul, ha]

theorem exact_trivial :
    Function.Exact (ideal k (⊤ : Subgroup G)).subtype (toBase k G) := by
  intro x
  constructor
  · intro hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    let L : Subgroup G := ⊤
    have hc (g : G) : unitVec k g • coset k L 1 = coset k L 1 := by
      rw [smul_coset]
      exact coset_eq k (QuotientGroup.eq.mpr (Subgroup.mem_top _))
    have he := invariant_smul k (coset k L 1) hc x
    change augmentation k G x = 0 at hx
    rw [hx, map_zero, zero_smul, coset, unitVec_one, ← map_smul, smul_eq_mul, mul_one] at he
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · rintro ⟨y, rfl⟩
    exact ideal_le_base k ⊤ y.property

variable [L.FiniteIndex]

def cosetTotal : Perm k L := by
  classical
  let _ := Fintype.ofFinite (G ⧸ L)
  exact ∑ q : G ⧸ L, coset k L q.out

theorem cosetTotal_invariant (g : G) : unitVec k g • cosetTotal k L = cosetTotal k L := by
  classical
  let _ := Fintype.ofFinite (G ⧸ L)
  unfold cosetTotal
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro q
  rw [smul_coset]
  apply coset_eq
  rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq']
  rfl

theorem aug_cosetTotal : aug k L (cosetTotal k L) = L.index • baseOne k G := by
  classical
  let _ := Fintype.ofFinite (G ⧸ L)
  unfold cosetTotal
  rw [map_sum]
  simp only [aug_coset, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card]
  rfl

def transfer : Base k G →ₗ[k[G]] Perm k L where
  toFun x := algebraMap k k[G] (show k from x) • cosetTotal k L
  map_add' x y := by
    change algebraMap k k[G] ((show k from x) + (show k from y)) • _ = _
    rw [map_add, add_smul]
  map_smul' a x := by
    change algebraMap k k[G] (augmentation k G a * (show k from x)) • cosetTotal k L =
      a • algebraMap k k[G] (show k from x) • cosetTotal k L
    rw [map_mul, ← mul_smul a, ← Algebra.commutes (show k from x) a,
      mul_smul _ a, invariant_smul k _ (cosetTotal_invariant k L) a, ← mul_smul,
      Algebra.commutes]

theorem transfer_aug (x : Base k G) : aug k L (transfer k L x) = L.index • x := by
  change aug k L (algebraMap k k[G] (show k from x) • cosetTotal k L) = _
  rw [map_smul, aug_cosetTotal, smul_comm]
  have hx : algebraMap k k[G] (show k from x) • baseOne k G = x := by
    change augmentation k G (algebraMap k k[G] (show k from x)) * 1 = (show k from x)
    rw [aug_coeff, mul_one]
  rw [hx]

theorem split_coprime (J : Subgroup G) [J.FiniteIndex] (h : Nat.Coprime L.index J.index) :
    ∃ (s : Base k G →ₗ[k[G]] (Perm k L × Perm k J))
      (r : (Perm k L × Perm k J) →ₗ[k[G]] Base k G), Function.LeftInverse r s := by
  let a := Nat.gcdA L.index J.index
  let b := Nat.gcdB L.index J.index
  refine ⟨(a • transfer k L).prod (b • transfer k J), (aug k L).coprod (aug k J), ?_⟩
  intro x
  change aug k L (a • transfer k L x) + aug k J (b • transfer k J x) = x
  have he : a * (L.index : ℤ) + b * (J.index : ℤ) = 1 := by
    rw [mul_comm a, mul_comm b, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]
    rfl
  rw [map_zsmul, map_zsmul, transfer_aug, transfer_aug,
    ← natCast_zsmul x, ← natCast_zsmul x, ← mul_smul, ← mul_smul,
    ← add_smul, he, one_smul]

end Parafree.Relative
