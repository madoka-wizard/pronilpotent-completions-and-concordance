module

public import Parafree.OpenProjection
public import Parafree.FiniteClasses
import Lean.Elab.Tactic.Omega

/-!
# Inversion of the coordinate map on a right transversal
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}

namespace Independent

variable (hi : Independent σ H) [H.Normal] [H.FiniteIndex]
  (r : (G ⧸ H) → G) (hr : ∀ g, ∃ t, ∃ h ∈ H, g = h*r t)

include hr in
theorem unique_index (g : G) : ∃! t, g*(r t)⁻¹ ∈ H := by
  let f (t : G ⧸ H) := QuotientGroup.mk' H (r t)
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H u
    obtain ⟨t,h,hh,he⟩ := hr g
    refine ⟨t,((same_class _ _ _).mp ?_).symm⟩
    rwa [he,mul_inv_cancel_right]
  obtain ⟨i,hi⟩ := hs (QuotientGroup.mk' H g)
  refine ⟨i,(same_class _ _ _).mpr hi.symm,fun j hj => ?_⟩
  exact ((Finite.injective_iff_surjective (f := f)).mpr hs) (((same_class _ _ _).mp hj).symm.trans hi.symm)

include hi hr

theorem restore [Fintype (G ⧸ H)] (hx : x ∈ hull σ ⊤) :
    ∑ i, proj σ H (x * σ (r i)⁻¹) * σ (r i) = x := by
  classical
  have hh := finite_hull H hx
  clear hx
  induction hh with
  | zero => simp [hi.proj_zero]
  | @single t a _ ha =>
    obtain ⟨i,hit,honly⟩ := unique_index r hr t
    rw [Finset.sum_eq_single i]
    · rw [mul_assoc,← map_mul,hi.proj_inside (mul_mem ha (in_hull hit)),
        mul_assoc,← map_mul,inv_mul_cancel_right]
    · intro j _ hj
      rw [mul_assoc,← map_mul,hi.proj_single (fun h => hj (honly _ h)) ha,zero_mul]
    exact fun h => False.elim (h (Finset.mem_univ _))
  | @add a b ha hb ia ib =>
    have h₁ := ha.mem_hull (show H ≤ ⊤ from le_top)
    have h₂ := hb.mem_hull (show H ≤ ⊤ from le_top)
    have he (t : G) := hi.proj_add (mul_mem h₁ (in_hull (Subgroup.mem_top t)))
      (mul_mem h₂ (in_hull (Subgroup.mem_top t)))
    simp only [add_mul,he,Finset.sum_add_distrib,ia,ib]

end Independent

end Parafree.Fractions
