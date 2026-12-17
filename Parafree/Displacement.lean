module

public import Parafree.RelativeIdeal

/-!
# The universal property of a relative augmentation ideal

Extend a derivation on a subgroup across a transversal of the left
cosets. Only the restriction of the extension to the ideal is linear over
the group ring. The target need not be a free module.
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u v w

open scoped MonoidAlgebra

variable (k : Type v) [CommRing k] {G : Type u} [Group G] (L : Subgroup G)

def tail (x : G) : L :=
  ⟨(QuotientGroup.mk x : G ⧸ L).out⁻¹ * x, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩

theorem tail_mul (x : G) (l : L) : tail L (x * l.val) = tail L x * l := by
  apply Subtype.ext
  simp only [tail, QuotientGroup.mk_mul_of_mem x l.property, Subgroup.coe_mul, mul_assoc]

theorem rep_tail (x : G) :
    (QuotientGroup.mk x : G ⧸ L).out * (tail L x).val = x := mul_inv_cancel_left _ _

structure Displacement (M : Type w) [AddCommGroup M] [Module k[G] M] where
  val : L → M
  mul : ∀ a b, val (a * b) = val a + unitVec k a.val • val b

namespace Displacement

variable {k L} {M : Type w} [AddCommGroup M] [Module k[G] M] (d : Displacement k L M)

def across (x : G) : M :=
  unitVec k (QuotientGroup.mk x : G ⧸ L).out • d.val (tail L x)

theorem across_mul (x : G) (l : L) :
    d.across (x * l.val) = d.across x + unitVec k x • d.val l := by
  rw [across, QuotientGroup.mk_mul_of_mem x l.property, tail_mul, d.mul,
    smul_add, ← mul_smul, ← unitVec_mul, rep_tail]
  rfl

section

def prolong : k[G] →+ M := by
  let _ : Module k M := Module.compHom M (algebraMap k k[G])
  exact (extend k d.across).toAddMonoidHom

theorem prolong_smul (a : k) (x : k[G]) :
    d.prolong (a • x) = algebraMap k k[G] a • d.prolong x := by
  let _ : Module k M := Module.compHom M (algebraMap k k[G])
  exact map_smul (extend k d.across) a x

@[simp] theorem prolong_unitVec (x : G) : d.prolong (unitVec k x) = d.across x := by
  let _ : Module k M := Module.compHom M (algebraMap k k[G])
  exact extend_unitVec k d.across x

theorem prolong_generator (x : k[G]) (l : L) :
    d.prolong (x * difference k l.val) = x • d.val l := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change d.prolong (unitVec k g * difference k l.val) = unitVec k g • d.val l
    rw [difference, mul_sub, mul_one, ← unitVec_mul, map_sub, prolong_unitVec,
      prolong_unitVec, across_mul, add_sub_cancel_left]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_smul]
  | smul a x hx =>
    rw [smul_mul_assoc, d.prolong_smul, hx, Algebra.smul_def a x, mul_smul]

theorem prolong_left (y : ideal k L) (x : k[G]) :
    d.prolong (x * y.val) = x • d.prolong y.val := by
  revert x
  refine ideal_induction k
    (fun z : ideal k L => ∀ x : k[G], d.prolong (x * z.val) = x • d.prolong z.val)
    ?_ ?_ ?_ ?_ y
  · intro l x
    have hh := d.prolong_generator 1 l
    rw [one_mul, one_smul] at hh
    exact (d.prolong_generator x l).trans (congrArg (fun z : M => x • z) hh.symm)
  · intro x
    change d.prolong (x * 0) = x • d.prolong 0
    rw [mul_zero, map_zero, smul_zero]
  · intro a b ha hb x
    change d.prolong (x * (a.val + b.val)) = x • d.prolong (a.val + b.val)
    rw [mul_add, map_add, ha, hb, map_add, smul_add]
  · intro r a ha x
    change d.prolong (x * (r * a.val)) = x • d.prolong (r * a.val)
    rw [← mul_assoc, ha, ha, mul_smul]

def lift : ideal k L →ₗ[k[G]] M where
  toFun x := d.prolong x.val
  map_add' x y := map_add d.prolong x.val y.val
  map_smul' x y := d.prolong_left y x

@[simp] theorem lift_delta (x : L) : d.lift (delta k L x) = d.val x := by
  have hh := d.prolong_generator 1 x
  rw [one_mul, one_smul] at hh
  exact hh

end

end Displacement

end Parafree.Relative
