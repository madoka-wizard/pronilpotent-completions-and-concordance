module

public import Parafree.SeriesExpansion
import Lean.Elab.Tactic.Omega

/-!
# Conjugation preserving the degree acts on all coefficients separately
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

open HahnSeries

attribute [local instance] Skew.division

variable [H.Normal] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

namespace Axis

variable (A : Axis σ H J Γ)

noncomputable def onSeries (f : D ≃+* D) : D⟦Γ⟧ →+* D⟦Γ⟧ where
  toFun X := X.map f
  map_zero' := by ext n; change f ((0 : D⟦Γ⟧).coeff n) = _;rw [coeff_zero,_root_.map_zero]
  map_one' := by
    ext n
    change f ((1 : D⟦Γ⟧).coeff n) = _
    rw [← single_zero_one,coeff_single]
    split <;> simp
  map_add' X Y := HahnSeries.map_add f.toAddMonoidHom
  map_mul' X Y := HahnSeries.map_mul f.toNonUnitalRingHom

theorem on_single (f : D ≃+* D) (n : Γ) (a : D) :
    onSeries f (single n a) = single n (f a) := by
  ext m
  change f ((single n a).coeff m) = _
  rw [coeff_single,coeff_single]
  split <;> simp

variable [J.Normal] {g : G}

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
def Preserves (A : Axis σ H J Γ) (g : G) : Prop :=
  ∀ t ∈ J, A.deg (g*t*g⁻¹) = A.deg t

theorem conjugate (hg : A.Preserves g) (hx : x ∈ hull σ J) :
    A.exp (conj σ g x) = onSeries (conj σ g) (A.exp x) := by
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨t,ht,rfl⟩ := h
    rw [conj_act,A.act (Subgroup.Normal.conj_mem inferInstance t ht g),hg _ ht,
      A.act ht,on_single,conj_act]
  | one =>
    rw [_root_.map_one,A.scalar (one_mem _),on_single,_root_.map_one (conj σ g)]
  | neg _ h ih =>
    rw [_root_.map_neg,A.neg (conj_mem g h),ih,A.neg h,_root_.map_neg]
  | add _ _ h k ih ik =>
    rw [_root_.map_add,A.add (conj_mem g h) (conj_mem g k),ih,ik,A.add h k,_root_.map_add]
  | mul _ _ h k ih ik =>
    rw [_root_.map_mul,A.mul (conj_mem g h) (conj_mem g k),ih,ik,A.mul h k,_root_.map_mul]
  | inv _ h ih =>
    rw [map_inv₀,A.inverse (conj_mem g h),ih,A.inverse h,map_inv₀]

theorem coeff_conj (hg : A.Preserves g) (hx : x ∈ hull σ J) (n : Γ) :
    (A.exp (conj σ g x)).coeff n = conj σ g ((A.exp x).coeff n) := by
  rw [A.conjugate hg hx]
  rfl

end Axis

end Parafree.Fractions
