module

public import Parafree.ProClosedIndependent
public import Parafree.SeriesSystem
import Lean.Elab.Tactic.Omega

/-!
# Independence for every subgroup containing a rational layer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

open Fractions

variable {α G : Type u} [Group G] {Q : Type w} [Group Q] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H N : Subgroup G} {p : ℕ} {e : G →* P α}

open Submodule

/-- For the overgroup it suffices to clear denominators inside its own crossed product. -/
theorem independent_of_ore [N.Normal] (hi : Independent σ N) (ho : LeftOre (polynomials σ N H))
    (h : N ≤ H) : Independent σ H := by
  let q := QuotientGroup.mk' N
  let S : Set (G ⧸ N) := q '' (H : Set G)
  choose r hr using QuotientGroup.mk'_surjective N
  have he (a b : G) : a*b⁻¹ ∈ N ↔ q a = q b := by
    rw [← QuotientGroup.eq_one_iff]
    change q (a*b⁻¹) = 1 ↔ _
    rw [map_mul,map_inv,mul_inv_eq_one]
  have hl : LinearIndependent (hull σ N) (fun i => σ (r i)) :=
    independent_family hi (fun i j hm => (hr i).symm.trans (((he _ _).mp hm).trans (hr j)))
  let V (A : Set (G ⧸ N)) := span (hull σ N) ((fun i => σ (r i)) '' A)
  have ht (A : Set (G ⧸ N)) (g : G) (hg : q g ∈ A) {x : D} (hx : x ∈ hull σ N) :
      x * σ g ∈ V A := by
    have hh : σ (r (q g)) ∈ V A := subset_span ⟨_,hg,rfl⟩
    have hm : g*(r (q g))⁻¹ ∈ N := (he _ _).mpr (hr _).symm
    have hu := (V A).smul_mem (⟨x * σ (g*(r (q g))⁻¹),mul_mem hx (in_hull hm)⟩ : hull σ N) hh
    change x * σ _ * σ _ ∈ V A at hu
    rwa [mul_assoc,← map_mul,inv_mul_cancel_right] at hu
  have hout {g : G} (hg : g ∉ H) : q g ∈ Sᶜ := by
    rintro ⟨k,hk,hkg⟩
    have hm : g * k⁻¹ ∈ H := h ((he _ _).mpr hkg.symm)
    exact hg (by simpa using H.mul_mem hm hk)
  refine independent_of_clearing ho (fun _ hx => ho.clear (poly_closure hx)) ?_
  intro x hx hx'
  refine Submodule.disjoint_def.mp (hl.disjoint_span_image (disjoint_compl_right (a := S))) x ?_ ?_
  · change Poly σ N H x at hx
    clear hx'
    induction hx with
    | zero => exact (V S).zero_mem
    | single hg ha => exact ht S _ ⟨_,hg,rfl⟩ ha
    | add _ _ h₁ h₂ => exact (V S).add_mem h₁ h₂
  clear hx
  induction hx' with
  | zero => exact (V Sᶜ).zero_mem
  | add _ _ h₁ h₂ => exact (V Sᶜ).add_mem h₁ h₂
  | @term x g hu hg =>
    change Poly σ N H x at hu
    induction hu with
    | zero => rw [zero_mul];exact (V Sᶜ).zero_mem
    | single hk ha =>
      rw [mul_assoc,← map_mul]
      exact ht Sᶜ _ (hout (fun h => hg ((H.mul_mem_cancel_left hk).mp h))) ha
    | add _ _ h₁ h₂ => rw [add_mul];exact (V Sᶜ).add_mem h₁ h₂

/-- Enlarging a normal subgroup with virtually abelian quotient preserves
independence. The larger subgroup need not be p-closed. -/
theorem independent_over [N.Normal] (hi : Independent σ N) (hv : VirtAb (G ⧸ N))
    (h : N ≤ H) : Independent σ H :=
  independent_of_ore hi (poly_ore H hi hv) h

theorem system_of_open [Group.FG G] (he : Function.Injective e) (hp : p.Prime)
    {M : Model G p} (hi : ∀ U, OpenAt p e U → Independent M.act U) :
    ∃ T : Tower G, System T M ∧ (∀ i, OpenAt p e (T.H i)) := by
  obtain ⟨T,ht,hc,_⟩ := Tower_data he hp
  exact ⟨T,⟨hp,fun {i} {_} h => independent_over (independent_closed hi (hc i)) (T.virtAb i) h⟩,ht⟩

end Parafree.Pro
