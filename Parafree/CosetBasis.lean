module

public import Parafree.CrossedWords
import Lean.Elab.Tactic.Omega

/-!
# A basis over the division closure of a normal subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


open Submodule

variable {J : Subgroup G} {Q : Type w} [Group Q] {t : Q → G}

omit [Group Q] in
theorem independent_family (hi : Independent σ H)
    (ht : ∀ i j, t i * (t j)⁻¹ ∈ H → i = j) :
    LinearIndependent (hull σ H) (fun i => σ (t i)) := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s f he j hj
  let z (i : Q) : D := (f i).val * σ (t i * (t j)⁻¹)
  have he' : ∑ i ∈ s, z i = 0 := by
    have hh := congrArg (· * σ (t j)⁻¹) he
    rw [Finset.sum_mul,zero_mul] at hh
    simpa only [z,map_mul,Subfield.smul_def,smul_eq_mul,mul_assoc] using hh
  have ho : Outside σ H (∑ i ∈ s.erase j, z i) :=
    Exterior.sum fun i h => Exterior.term (f i).property
      (fun hh => (Finset.mem_erase.mp h).1 (ht _ _ hh))
  have hz : z j = (f j).val := by simp only [z,mul_inv_cancel,map_one,mul_one]
  rw [← Finset.sum_erase_add _ _ hj,hz,add_eq_zero_iff_eq_neg] at he'
  have hn := hi _ (neg_mem (f j).property) (he' ▸ ho)
  exact Subtype.ext (neg_eq_zero.mp hn)

theorem graded_family [H.Normal] (σ : G →* D)
    (ht : ∀ i j, (t i*t j)*(t (i*j))⁻¹ ∈ H) :
    Graded (hull σ H) (fun i => σ (t i)) := by
  intro i j k
  let u := t i * t j * (t (i*j))⁻¹
  refine ⟨⟨conj σ (t i) k.val * σ u,mul_mem (conj_mem _ k.property)
    (in_hull (ht _ _))⟩,?_⟩
  change σ (t i) * (k.val * σ (t j)) = conj σ (t i) k.val * σ u * σ (t (i*j))
  rw [← mul_assoc,move_across σ (t i) k.val,mul_assoc,← map_mul,mul_assoc,
    ← map_mul,show u * t (i*j) = t i * t j by simp [u]]

omit [Group Q] in
theorem mem_poly_iff (ht : ∀ i, t i ∈ J) (hc : ∀ g ∈ J, ∃ i, g*(t i)⁻¹ ∈ H) :
    Poly σ H J x ↔ x ∈ span (hull σ H) (Set.range fun i => σ (t i)) := by
  constructor
  · intro hx
    induction hx with
    | zero => exact zero_mem _
    | add _ _ h₁ h₂ => exact add_mem h₁ h₂
    | @single g a hg ha =>
      obtain ⟨i,hi⟩ := hc g hg
      let S := span (hull σ H) (Set.range fun i => σ (t i))
      have hh : σ (t i) ∈ S := subset_span ⟨i,rfl⟩
      have hh' := S.smul_mem (⟨a * σ (g*(t i)⁻¹),mul_mem ha (in_hull hi)⟩ : hull σ H) hh
      change a * σ (g*(t i)⁻¹) * σ (t i) ∈ S at hh'
      rwa [mul_assoc,← map_mul,inv_mul_cancel_right] at hh'
  intro hx
  induction hx using Submodule.span_induction with
  | zero => exact .zero
  | add _ _ _ _ h₁ h₂ => exact .add h₁ h₂
  | mem _ h => obtain ⟨i,rfl⟩ := h;exact .act (ht i)
  | smul k _ _ ih => exact ih.smul k.property

theorem poly_left_ore [H.Normal] (hi : Independent σ H)
    (hg : SmallGrowth Q) (ht : ∀ i, t i ∈ J) (hc : ∀ g ∈ J, ∃ i, g*(t i)⁻¹ ∈ H)
    (hs : ∀ i j, t i * (t j)⁻¹ ∈ H → i = j)
    (hm : ∀ i j, (t i*t j)*(t (i*j))⁻¹ ∈ H) :
    LeftOre (polynomials σ H J) := by
  intro a ha b hb hn
  obtain ⟨u,hu,hu',v,hv,he⟩ := common_left (hull σ H) (fun i => σ (t i)) hg
    (graded_family σ hm) (independent_family hi hs)
    ((mem_poly_iff ht hc).mp ha) ((mem_poly_iff ht hc).mp hb) hn
  exact ⟨u,(mem_poly_iff ht hc).mpr hu,hu',v,(mem_poly_iff ht hc).mpr hv,he⟩

end Parafree.Fractions
