module

public import Parafree.WeightProduct
public import Parafree.WeightNovikov
import Lean.Elab.Tactic.Omega

/-!
# A single right denominator in nonnegative degrees
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

open HahnSeries
attribute [local instance] Skew.division
open scoped Classical

def twist (n : ℤ) (a : L.DK) : L.DK :=
  ⟨conj L.restricted (L.power n) a.val, by
    have hh := conj_mem (L.power n) (L.axis_scalar a.property)
    rwa [L.kernel_field] at hh⟩

theorem twist_zero (n : ℤ) : L.twist n 0 = 0 := Subtype.ext (map_zero _)

theorem twist_add (n : ℤ) (a b : L.DK) :
    L.twist n (a+b) = L.twist n a + L.twist n b := Subtype.ext (map_add _ _ _)

def atom (g : G) : L.DK :=
  if hg : g ∈ L.F then
    ⟨L.c g * M.act (L.t ^ L.W.val g)⁻¹,by
      have hh := L.inside hg
      have hk : g * (L.t ^ L.W.val g)⁻¹ ∈ L.W.kernel :=
        ⟨(T.H m).mul_mem hh ((T.H m).inv_mem (L.power _).property),by
          erw [L.W.diff hh (L.power (L.W.val g)).property,L.value_power,sub_self]⟩
      change P.trace false m _ * M.act g * _ ∈ _
      rw [mul_assoc,← map_mul]
      exact mul_mem (hull_mono L.W.le_kernel
        (P.trace_mem false m (mul_mem L.global (System.act_all _ _)))) (in_hull hk)⟩
  else 0

def degree (g : G) := L.W.val g + L.B

def den : ℤ →₀ L.DK := ∑ g ∈ L.F, Finsupp.single (L.degree g) (L.atom g)

def translate : M.D := L.f*M.act (L.t^L.B)

theorem den_bound (j : ℤ) (h : j ∈ L.den.support) : 0 ≤ j ∧ j ≤ L.B + L.B := by
  obtain ⟨g,hg,rfl⟩ := atoms_support _ _ _ h
  have ha : -L.B ≤ L.W.val g := L.bound g hg false
  have hb : -L.B ≤ -L.W.val g := L.bound g hg true
  unfold degree
  omega

theorem den_mem : L.translate ∈ L.DH :=
  mul_mem (L.poly.mem_hull (T.le _)) (in_hull (L.power _).property)

theorem den_ne : L.translate ≠ 0 := by
  obtain ⟨a,ha⟩ := L.ne
  have hf : L.f ≠ 0 := by
    intro he
    have hz := L.nonzero a ha
    rw [he,P.part_zero] at hz
    exact hz rfl
  exact mul_ne_zero hf (act_ne_zero _ _)

theorem den_eq :
    L.translate = ∑ g ∈ L.F, (L.atom g).val * M.act (L.t ^ L.degree g) := by
  calc
    _ = (∑ g ∈ L.F, L.c g)*M.act (L.t^L.B) := congrArg (· * M.act (L.t^L.B)) L.expansion
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [atom,dif_pos hg,degree,zpow_add,map_mul]
      change _ = (L.c g * M.act (L.t ^ L.W.val g)⁻¹) * _
      rw [← mul_assoc,mul_assoc (L.c g),← map_mul,inv_mul_cancel,map_one,mul_one]

theorem monomial_block (n j : ℤ) (a : L.DK) (hx : x ∈ L.DH) :
    L.block s (x * (a.val * M.act (L.t^j))) (orient s n) =
      L.block s x (orient s (n-j)) * (a.val * M.act (L.t^j)) := by
  have he := (L.axis s).term (Subgroup.mem_top (L.power j)) (L.axis_scalar a.property)
  rw [L.power_degree] at he
  have hy : a.val * M.act (L.t^j) ∈ L.DH :=
    mul_mem (hull_mono L.W.kernel_le a.property) (in_hull (L.power j).property)
  change (L.axis s).exp (a.val * M.act (L.t^j)) =
    single (orient s j) (a.val * M.act (L.t^j)) at he
  rw [block,(L.axis s).mul (L.axis_mem hx) (L.axis_mem hy),he,coeff_mul_single,orient_sub]
  rfl

theorem monomial_coeff (n j : ℤ) (a : L.DK) (hx : x ∈ L.DH) :
    L.coeff s (x * (a.val * M.act (L.t^j))) n =
      L.coeff s x (n-j) * (L.twist (n-j) a).val := by
  have hc : M.act (L.t^j) * M.act (L.t^n)⁻¹ = M.act (L.t^(n-j))⁻¹ := by
    rw [← map_mul,← zpow_sub,← zpow_neg,neg_sub]
  rw [coeff,monomial_block L s _ _ _ hx,coeff]
  change _ = _ * (M.act (L.t^(n-j))*a.val*M.act (L.t^(n-j))⁻¹)
  have hi : M.act (L.t^(n-j))⁻¹ * M.act (L.t^(n-j)) = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  simp only [mul_assoc,hc,← mul_assoc (M.act (L.t^(n-j))⁻¹) (M.act (L.t^(n-j))),hi,one_mul]

end Window

end Parafree.Fractions
