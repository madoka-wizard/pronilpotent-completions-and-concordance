module

public import Parafree.HmlConjugation
import Lean.Elab.Tactic.Omega

/-!
# Augmentation and norm on sums of copies of the regular module
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory Finsupp Cover Family
open scoped MonoidAlgebra

variable (R Q : Type) [CommRing R] [Group Q]

theorem aug_single (q : Q) (r : R) :
    (aug R Q).hom (MonoidAlgebra.single q r) = r := by
  rw [← mul_one r,← MonoidAlgebra.smul_single',map_smul,aug,send,
    Rep.leftRegularHomEquiv_symm_single]
  rfl

theorem aug_right (q : Q) : right R q ≫ aug R Q = aug R Q := by
  rw [right,send_comp,aug_single]
  rfl

theorem right_one : right R (1 : Q) = 𝟙 _ := by
  rw [right,inv_one]
  exact send_unique (𝟙 _)

theorem right_mul (q b : Q) : right R (q*b) = right R b ≫ right R q := by
  change _ = send (Cover.regular R Q) (MonoidAlgebra.single b⁻¹ (1 : R)) ≫ right R q
  rw [send_comp,right_single,right,mul_inv_rev]

def atOne : R[Q] →ₗ[R] R :=
  (Finsupp.lapply 1).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem atOne_right (q : Q) (x : R[Q]) :
    atOne R Q ((right R q).hom x) = x.coeff q := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,MonoidAlgebra.coeff_add,Finsupp.add_apply,hx,hy]
  | single b r =>
    rw [right_single]
    change (Finsupp.single (b*q⁻¹) r : Q →₀ R) 1 = (Finsupp.single b r) q
    simp [Finsupp.single_apply,mul_inv_eq_one]

variable [Fintype Q]

def norm : Surface.trivial R Q ⟶ Cover.regular R Q :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton R R[Q] (∑ q : Q, MonoidAlgebra.single q 1),by
    intro g
    apply LinearMap.ext
    intro r
    change r • (∑ q : Q, MonoidAlgebra.single q (1 : R)) =
      (Cover.regular R Q).ρ g (r • (∑ q : Q, MonoidAlgebra.single q (1 : R)))
    rw [map_smul,map_sum]
    congr 1
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro q
    exact act_atom g q (1 : R)⟩

theorem norm_apply (r : R) :
    (norm R Q).hom r = ∑ q : Q, MonoidAlgebra.single q r := by
  change r • (∑ q : Q, MonoidAlgebra.single q (1 : R)) = _
  simp only [Finset.smul_sum,MonoidAlgebra.smul_single',mul_one]

theorem norm_coeff (r : R) (q : Q) : ((norm R Q).hom r).coeff q = r := by
  classical
  rw [norm_apply,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem right_norm (q : Q) (r : R) : (right R q).hom ((norm R Q).hom r) = (norm R Q).hom r := by
  rw [norm_apply,map_sum]
  apply Fintype.sum_equiv (Equiv.mulRight q⁻¹)
  intro b
  exact right_single R q b r

theorem norm_injective : Function.Injective (push (norm R Q)) := by
  intro x y he
  ext s
  have h : (norm R Q).hom (x s) = (norm R Q).hom (y s) := DFunLike.congr_fun he s
  exact (norm_coeff R Q (x s) 1).symm.trans
    ((congrArg (atOne R Q) h).trans (norm_coeff R Q (y s) 1))

theorem norm_iff (x : Bits →₀ R[Q]) :
    (∃ y : Bits →₀ R, push (norm R Q) y = x) ↔ ∀ q : Q, push (right R q) x = x := by
  constructor
  · rintro ⟨y,rfl⟩ q
    exact Finsupp.ext fun s => right_norm R Q q (y s)
  · intro h
    refine ⟨Finsupp.mapRange (atOne R Q) (map_zero _) x,?_⟩
    refine Finsupp.ext fun s => MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun q => ?_)
    change ((norm R Q).hom (atOne R Q (x s))).coeff q = (x s).coeff q
    rw [norm_coeff,← atOne_right R Q q]
    have he : (right R q).hom (x s) = x s := DFunLike.congr_fun (h q) s
    rw [he]

end Parafree.Pro.Homology.Cosets
