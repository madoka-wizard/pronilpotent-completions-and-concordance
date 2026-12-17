module

public import Parafree.FactorIdentify
import Lean.Elab.Tactic.Omega

/-!
# A double coset test for intersections with a smaller system of generators
-/

@[expose] public section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

open scoped Classical

variable {W : Subgroup G}

theorem gate (h : Generates U V S) (he : Extends U V S)
    (hw : W ≤ U) (hj : Generates W J S) (hjv : J ≤ V)
    (hg : g ∈ V) (hx : x ∈ J) (hn : x ≠ 1) (hm : g*x*g⁻¹ ∈ U) :
    ∃ a ∈ U, ∃ b ∈ J, g = a*b := by
  let c (a : G) (q : G ⧸ J) : G := if Mark (J := J) U q then 1 else a
  have hc : Cocy (J := J) U c := by
    intro x hx y _ q
    simp only [c,mark_iff hx]
    split <;> simp
  obtain ⟨d,hd,h₁,h₂⟩ := cocycle_extension h he hc
  have hh : ∀ a ∈ J, d a (start J) = 1 := by
    apply hj.eq_law (k := fun _ => 1) (hd.at_start hjv)
      (fun _ _ _ _ => (one_mul _).symm)
    · intro a ha
      rw [h₁ _ (hw ha)]
      exact if_pos (marked U J)
    intro a ha
    rw [h₂ _ ha];rfl
  have ht := hd _ (h.le hm) _ hg (g • start J)
  have heq : (g*x*g⁻¹)⁻¹ • (g • start J) = g • start J := by
    rw [← mul_smul,mul_inv_rev,inv_inv,mul_inv_rev,mul_assoc,inv_mul_cancel_right,
      mul_smul,show x⁻¹ • start J = start J from Fractions.start_fixed J ⟨_,J.inv_mem hx⟩]
  rw [inv_mul_cancel_right,hd _ hg _ (hjv hx),inv_smul_smul,hh _ hx,mul_one,heq,
    h₁ _ hm] at ht
  have hmk : Mark (J := J) U (g • start J) := by
    by_contra hh
    have he' : g*x*g⁻¹ = 1 := mul_right_cancel
      (show g*x*g⁻¹ * d g (g • start J) = 1 * d g (g • start J) by
        rw [one_mul];simpa only [c,if_neg hh] using ht.symm)
    apply hn
    have ht' := mul_inv_eq_one.mp he'
    exact mul_left_cancel (ht'.trans (mul_one _).symm)
  obtain ⟨a,ha,ha'⟩ := hmk
  change _ = QuotientGroup.mk (g*1) at ha'
  rw [mul_one] at ha'
  exact ⟨a,ha,a⁻¹*g,QuotientGroup.eq.mp ha',(mul_inv_cancel_left _ _).symm⟩

theorem meet (h : Generates U V S) (he : Extends U V S)
    (hw : W ≤ U) (hj : Generates W J S) : U ⊓ J ≤ W := by
  obtain ⟨k,hl,h₁,h₂⟩ := he G id (fun _ => 1) (fun _ _ _ _ => rfl)
  let A : Subgroup G :=
    { carrier := {a | a ∈ V ∧ k a ∈ W}
      one_mem' := ⟨V.one_mem,by rw [hl.one];exact W.one_mem⟩
      mul_mem' := fun hx hy => ⟨V.mul_mem hx.1 hy.1,by
        rw [hl _ hx.1 _ hy.1];exact W.mul_mem hx.2 hy.2⟩
      inv_mem' := fun hx => ⟨V.inv_mem hx.1,by rw [hl.inv hx.1];exact W.inv_mem hx.2⟩ }
  have le : J ≤ A := hj.least (fun x hx =>
    ⟨h.le (hw hx),by rw [h₁ x (hw hx)];exact hx⟩)
    (fun x hx => ⟨h.mem hx,by rw [h₂ x hx];exact W.one_mem⟩)
  intro x hx
  have h' := (le hx.2).2
  rw [h₁ _ hx.1] at h'
  exact h'

end Parafree.Coherence.Factor
