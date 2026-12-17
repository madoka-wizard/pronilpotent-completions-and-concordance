module

public import Parafree.HmlCrossed
import Lean.Elab.Tactic.Omega

/-!
# Coordinates for the first bar differential using a finite quotient
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp

variable {α Q R : Type} [Group Q] [CommRing R] {π : P α →* Q} {i : α}

/-- Coefficients of one coordinate of the universal derivation, evaluated on Q. -/
structure Coordinate (π : P α →* Q) (R : Type) [CommRing R] (i : α) where
  val : P α → Q → R
  law : ∀ g h q, val (g*h) q = val g q + val h ((π g)⁻¹*q)
  self : val (gen i) 1 = 1
  other : ∀ j q, (j ≠ i ∨ q ≠ 1) → val (gen j) q = 0

theorem coordinate [Finite α] [Finite Q] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p Q)
    (π : P α →* Q) (e : ℕ) (i : α) : Nonempty (Coordinate π (ZMod (p^e)) i) := by
  classical
  let R := ZMod (p^e)
  let A := Multiplicative R
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ := hp.isNilpotent
  let _ := (Wreath.isPGroup (cp_group p e) hp).isNilpotent
  let a : α → A ≀ᵣ Q := fun j =>
    ⟨fun q => Multiplicative.ofAdd (if j = i ∧ q = 1 then 1 else 0),π (gen j)⟩
  obtain ⟨f,_,hf⟩ := extend_nil (FreeGroup.lift a)
  have he (j : α) : f (gen j) = a j := (hf _).trans FreeGroup.lift_apply_of
  have hr : (RegularWreathProduct.rightHom.comp f) = π :=
    on_letters fun j => by rw [MonoidHom.comp_apply,he]; rfl
  have ht (x : P α) : (f x).right = π x := DFunLike.congr_fun hr x
  refine ⟨⟨fun g q => ((f g).left q).toAdd,?_,?_,?_⟩⟩
  · intro g h q
    rw [map_mul,RegularWreathProduct.mul_left,ht]
    rfl
  · rw [he]
    change (if i = i ∧ (1 : Q) = 1 then (1 : R) else 0) = 1
    simp
  · intro j q h
    rw [he]
    exact if_neg (show ¬ (j = i ∧ q = 1) from fun k => h.elim (· k.1) (· k.2))

namespace Coordinate

variable [Fintype Q] (a : Coordinate π R i) (M : Rep.{0} R Q)

def linear : (P α →₀ M) →ₗ[R] M :=
  lsum R fun g => ∑ q : Q, a.val g q • M.ρ q⁻¹

theorem formula (g : P α) (m : M) :
    a.linear M (single g m) = ∑ q : Q, a.val g q • M.ρ q⁻¹ m := by
  rw [linear,lsum_single,LinearMap.sum_apply]
  rfl

theorem crossed : Crossed π M (a.linear M).toAddMonoidHom := by
  intro g h m
  change a.linear M (single (g*h) m) = a.linear M (single g m) +
    a.linear M (single h (M.ρ (π g)⁻¹ m))
  simp only [formula,a.law,add_smul,Finset.sum_add_distrib]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft (π g)⁻¹)
  intro q
  simp only [Equiv.coe_mulLeft,mul_inv_rev,inv_inv]
  rw [← Module.End.mul_apply,← map_mul,mul_assoc,mul_inv_cancel,mul_one]

theorem self_linear (m : M) : a.linear M (single (gen i) m) = m := by
  classical
  rw [formula,Finset.sum_eq_single 1]
  · rw [a.self,inv_one,map_one,Module.End.one_apply,one_smul]
  · intro q _ h
    rw [a.other _ q (Or.inr h),zero_smul]
  · simp

theorem other_linear {j : α} (hj : j ≠ i) (m : M) :
    a.linear M (single (gen j) m) = 0 := by
  rw [formula]
  exact Finset.sum_eq_zero fun q _ => by rw [a.other _ q (Or.inl hj),zero_smul]

theorem natural {N : Rep.{0} R Q} (f : M ⟶ N) (x : P α →₀ M) :
    a.linear N (Finsupp.mapRange.linearMap f.hom.toLinearMap x) = f.hom (a.linear M x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single g m =>
    have he : Finsupp.mapRange.linearMap f.hom.toLinearMap (single g m) = single g (f.hom m) :=
      Finsupp.mapRange_single (hf := f.hom.toLinearMap.map_zero)
    rw [he,formula,formula,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul]
    exact congrArg (a.val g q • ·) (Rep.hom_comm_apply f q⁻¹ m).symm

end Coordinate

end Parafree.Pro.Homology.Cover
