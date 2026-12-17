module

public import Parafree.SeriesConjugation
import Lean.Elab.Tactic.Omega

/-!
# The normalized coefficient map on one layer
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

noncomputable def take (x : D) : D := (A.exp x).coeff 0

@[simp] theorem take_zero : A.take 0 = 0 := by rw [take,A.zero,coeff_zero]

theorem take_add (hx : x ∈ hull σ J) (hy : y ∈ hull σ J) :
    A.take (x+y) = A.take x + A.take y := by
  rw [take,A.add hx hy,coeff_add]
  rfl

theorem take_smul (hx : x ∈ hull σ J) (hy : y ∈ hull σ H) :
    A.take (y*x) = y*A.take x := by
  rw [take,A.mul (hull_mono A.le hy) hx,A.scalar hy,coeff_single_mul,sub_zero]
  rfl

theorem take_right (hx : x ∈ hull σ J) (hy : y ∈ hull σ H) :
    A.take (x*y) = A.take x*y := by
  rw [take,A.mul hx (hull_mono A.le hy),A.scalar hy,coeff_mul_single,sub_zero]
  rfl

theorem take_scalar (hx : x ∈ hull σ H) : A.take x = x := by
  rw [take,A.scalar hx,coeff_single,if_pos rfl]

theorem take_conj [J.Normal] {g : G} (hg : A.Preserves g) (hx : x ∈ hull σ J) :
    A.take (conj σ g x) = conj σ g (A.take x) := A.coeff_conj hg hx _

theorem take_into (hx : x ∈ hull σ J) : A.take x ∈ hull σ H :=
  Layer.Hom.at_zero (L := A.toLayer) (A := Coeff.full σ H) (A.good hx 0)

theorem take_act {g : G} (hg : g ∈ J) [Decidable (g ∈ H)] :
    A.take (σ g) = if g ∈ H then σ g else 0 := by
  rw [take,A.act hg,coeff_single]
  simp only [eq_comm (a := (0:Γ)), A.ker _ hg]

theorem norm_coeff (hx : x ∈ hull σ J) {g : G} (hg : g ∈ J) :
    A.take (x*σ g⁻¹) = (A.exp x).coeff (A.deg g)*σ g⁻¹ := by
  rw [take,A.mul hx (in_hull (J.inv_mem hg)),A.act (J.inv_mem hg),coeff_mul_single,
    A.toLayer.inv hg,zero_sub,neg_neg]

theorem has_degree (hx : x ∈ hull σ J) {n : Γ} (hn : (A.exp x).coeff n ≠ 0) :
    ∃ g ∈ J, A.deg g = n :=
  let ⟨g,hg,he,_⟩ := (show A.toLayer.Hom (Coeff.full σ H) n _ from A.good hx n).resolve_left hn
  ⟨g,hg,he⟩

theorem has_component (hx : x ∈ hull σ J) (hn : x ≠ 0) :
    ∃ g ∈ J, A.take (x*σ g⁻¹) ≠ 0 := by
  have hh := leadingCoeff_ne_zero.mpr (mt (A.zero_iff hx).mp hn)
  rw [leadingCoeff_eq] at hh
  obtain ⟨g,hg,he⟩ := A.has_degree hx hh
  exact ⟨g,hg,by rw [A.norm_coeff hx hg,he];exact mul_ne_zero hh (act_ne_zero σ _)⟩

end Axis

end Parafree.Fractions
