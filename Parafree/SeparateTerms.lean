module

public import Parafree.IntegralTerms
public import Parafree.SeriesCoefficient
import Lean.Elab.Tactic.Omega

/-!
# Separating the support at a deeper normal subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {S U : Set G} {p : ℕ}

def Apart (H : Subgroup G) (S : Set G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ H → a = b

theorem Apart.subset (h : Apart H S) (hu : U ⊆ S) : Apart H U :=
  fun _ ha _ hb => h _ (hu ha) _ (hu hb)

theorem Apart.right (h : Apart H S) (g : G) : Apart H ((fun a => a*g) '' S) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at he
  rw [h _ ha _ hb he]

theorem Apart.conjugate [H.Normal] (h : Apart H S) (g : G) :
    Apart H ((fun a => g*a*g⁻¹) '' S) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
  have hh := Subgroup.Normal.conj_mem (inferInstance : H.Normal) _ he g⁻¹
  have hz : a*b⁻¹ ∈ H := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,
      mul_one] using hh
  rw [h _ ha _ hb hz]

variable {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {J : Subgroup G} [H.Normal]

theorem Terms.take (A : Axis σ H J Γ) (hx : Terms σ S x) (hS : S ⊆ J) :
    Terms σ (S ∩ H) (A.take x) := by
  classical
  induction hx with
  | zero => rw [A.take_zero];exact .zero
  | add h k h₁ h₂ =>
    rw [A.take_add (h.mem_hull hS) (k.mem_hull hS)]
    exact .add h₁ h₂
  | @term g n hg =>
    rw [A.take_smul (in_hull (hS hg)) (natCast_mem _ n),A.take_act (hS hg)]
    split
    · exact .term n ⟨hg,by assumption⟩
    rw [mul_zero]
    exact .zero

end Parafree.Fractions
