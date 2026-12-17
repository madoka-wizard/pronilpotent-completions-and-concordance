module

public import Parafree.WeightDenominator
import Lean.Elab.Tactic.Omega

/-!
# The Laurent coefficient maps as linear functionals
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

def space : Submodule L.DK M.D where
  carrier := L.DH
  add_mem' := fun hx hy => add_mem hx hy
  zero_mem' := zero_mem _
  smul_mem' a _ hx := mul_mem (hull_mono L.W.kernel_le a.property) hx

def takeAt (n : ℤ) : L.space →ₗ[L.DK] L.DK where
  toFun x := ⟨_,L.coeff_mem s n x.property⟩
  map_add' x y := Subtype.ext (L.coeff_add s n x.property y.property)
  map_smul' a x := Subtype.ext (L.coeff_scalar s n x.property a.property)

def right : L.space →ₗ[L.DK] L.space where
  toFun x := ⟨x.val * L.translate,show x.val * L.translate ∈ L.DH from mul_mem (show x.val ∈ L.DH from x.property) L.den_mem⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (mul_assoc _ _ _)

theorem right_inj : Function.Injective L.right :=
  fun _ _ h => Subtype.ext (mul_right_cancel₀ L.den_ne (congrArg Subtype.val h))

theorem coeff_sum {I : Type*} (S : Finset I) (f : I → M.D)
    (h : ∀ i ∈ S, f i ∈ L.DH) (n : ℤ) :
    L.coeff s (∑ i ∈ S, f i) n = ∑ i ∈ S, L.coeff s (f i) n := by
  rw [coeff,L.block_sum s _ _ h,Finset.sum_mul]
  rfl

theorem take_product (x : L.space) (n : ℤ) :
    L.takeAt s n (L.right x) =
      rightProductCoeff L.twist (fun j => L.takeAt s j x) L.den n := by
  rw [den,right_product_atoms L.twist L.twist_zero L.twist_add]
  apply Subtype.ext
  change L.coeff s (x.val * L.translate) n = _
  erw [L.den_eq,Finset.mul_sum,L.coeff_sum s _ _ (fun g _ =>
    mul_mem (show x.val ∈ L.DH from x.property)
      (mul_mem (hull_mono L.W.kernel_le (L.atom g).property) (in_hull (L.power (L.degree g)).property)))]
  have hs {ι : Type u} (S : Finset ι) (f : ι → L.DK) :
      (∑ i ∈ S, f i).val = ∑ i ∈ S, (f i).val := map_sum L.DK.subtype f S
  rw [hs]
  exact Finset.sum_congr rfl fun g _ => L.monomial_coeff s _ _ _ x.property

theorem coeff_agree (h : Poly M.act (T.N m) (T.H m) x) (n : ℤ) :
    L.coeff false x n = L.coeff true x n := by
  induction h with
  | zero => rw [L.coeff_zero,L.coeff_zero]
  | @single t a ht ha =>
    have he (s : Bool) : (L.w s).val t = orient s n ↔ L.W.val t = n :=
      (orient_inj s).eq_iff
    rw [coeff,coeff,L.block_term false ht ha,L.block_term true ht ha]
    simp only [he]
  | add h k ih ik =>
    rw [L.coeff_add false _ (h.mem_hull (T.le _)) (k.mem_hull (T.le _)),
      L.coeff_add true _ (h.mem_hull (T.le _)) (k.mem_hull (T.le _)),ih,ik]

theorem coeff_cleared (h : L.Ready x) (n : ℤ) :
    L.coeff false (L.core x * L.translate) n =
      L.coeff true (L.core x * L.translate) n := by
  have he : L.core (x*L.f) = L.core x * L.f :=
    L.independent.proj_mul_right h.1 (L.poly.mem_hull (T.le _))
  rw [translate,← mul_assoc,← he]
  exact L.coeff_agree ((L.poly_core h.2).mul (.act (L.power _).property)) n

end Window

end Parafree.Fractions
