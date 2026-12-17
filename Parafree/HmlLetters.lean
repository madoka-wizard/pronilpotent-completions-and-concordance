module

public import Parafree.HmlNormalForm
import Lean.Elab.Tactic.Omega

/-!
# Comparing one-chains on the free group and on the completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp groupHomology

variable {α R Q A : Type} [Group Q] [CommRing R] [AddCommGroup A]

theorem free_crossed (φ : FreeGroup α →* Q) (M : Rep.{0} R Q)
    (u v : (FreeGroup α →₀ M) →+ A) (hu : Crossed φ M u) (hv : Crossed φ M v)
    (he : ∀ i m, u (single (FreeGroup.of i) m) = v (single (FreeGroup.of i) m)) : u = v := by
  have one (m : M) : u (single 1 m) = v (single 1 m) := by
    have h (w : (FreeGroup α →₀ M) →+ A) (hw : Crossed φ M w) : w (single 1 m) = 0 := by
      have hh := hw 1 1 m
      rw [one_mul,map_one,inv_one,map_one,Module.End.one_apply] at hh
      exact add_left_cancel (hh.symm.trans (add_zero _).symm)
    rw [h u hu,h v hv]
  apply AddMonoidHom.ext
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z t hz ht => rw [map_add,map_add,hz,ht]
  | single g m =>
    induction g using FreeGroup.induction_on generalizing m with
    | C1 => exact one m
    | of i => exact he i m
    | inv_of i ih =>
      have h := one (M.ρ (φ (FreeGroup.of i)) m)
      rw [← mul_inv_cancel (FreeGroup.of i),hu,hv,ih,
        ← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at h
      exact add_left_cancel h
    | mul x y hx hy => rw [hu,hv,hx,hy]

variable (π : P α →* Q) (M : Rep.{0} R Q)

abbrev freeMap := π.comp (unit (FreeGroup α))
abbrev freeRep := Rep.res (freeMap π) M

abbrev uChain := chainsMap₁ (B := Rep.res π M) (unit (FreeGroup α)) (𝟙 (freeRep π M))
abbrev uCycle := mapCycles₁ (B := Rep.res π M) (unit (FreeGroup α)) (𝟙 (freeRep π M))
abbrev uOne := groupHomology.map (B := Rep.res π M) (unit (FreeGroup α)) (𝟙 (freeRep π M)) 1

theorem u_single (g : FreeGroup α) (m : M) :
    uChain π M (single g m) = single (unit (FreeGroup α) g) m := by
  simp [uChain,chainsMap₁]

theorem d_u (x : FreeGroup α →₀ M) :
    d₁₀ (Rep.res π M) (uChain π M x) = d₁₀ (freeRep π M) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single g m =>
    rw [u_single,d₁₀_single,d₁₀_single,← map_inv]
    rfl

theorem u_pi (x : cycles₁ (freeRep π M)) :
    uOne π M (H1π _ x) = H1π _ (uCycle π M x) :=
  H1π_comp_map_apply (B := Rep.res π M) (unit (FreeGroup α)) (𝟙 (freeRep π M)) x

variable [Fintype α] [Fintype Q] (a : ∀ i, Coordinate π R i)

def toFree : (P α →₀ M) →+ (FreeGroup α →₀ M) :=
  AddMonoidHom.mk' (fun z => ∑ i, single (FreeGroup.of i) ((a i).linear M z))
    (fun z t => by simp only [map_add,single_add,Finset.sum_add_distrib])

theorem u_toFree (z : P α →₀ M) : uChain π M (toFree π M a z) = normalForm π M a z := by
  change uChain π M (∑ i, single (FreeGroup.of i) ((a i).linear M z)) = _
  rw [map_sum]
  change _ = ∑ i, single (gen i) ((a i).linear M z)
  exact Finset.sum_congr rfl fun i _ => u_single π M (FreeGroup.of i) _

theorem toFree_gen (j : α) (m : M) :
    toFree π M a (single (gen j) m) = single (FreeGroup.of j) m := by
  classical
  change (∑ i, single (FreeGroup.of i) ((a i).linear M (single (gen j) m))) = _
  rw [Finset.sum_eq_single j]
  · rw [(a j).self_linear]
  · intro i _ hi
    rw [(a i).other_linear M (Ne.symm hi),single_zero]
  · simp

theorem toFree_crossed : Crossed π M (toFree π M a) := by
  intro g h m
  have ht (i : α) : (a i).linear M (single (g*h) m) =
      (a i).linear M (single g m) + (a i).linear M (single h (M.ρ (π g)⁻¹ m)) :=
    (a i).crossed M g h m
  change (∑ i, single (FreeGroup.of i) ((a i).linear M (single (g*h) m))) =
    (∑ i, single (FreeGroup.of i) ((a i).linear M (single g m))) +
      ∑ i, single (FreeGroup.of i) ((a i).linear M (single h (M.ρ (π g)⁻¹ m)))
  simp only [ht,single_add,Finset.sum_add_distrib]

theorem toFree_u (z : FreeGroup α →₀ M) :
    quotient (freeMap π) M z = quotient (freeMap π) M (toFree π M a (uChain π M z)) := by
  let q := quotient (freeMap π) M
  let v := q.comp ((toFree π M a).comp (uChain π M).hom.toAddMonoidHom)
  have hc : Crossed (freeMap π) M v := by
    intro g h m
    change q (toFree π M a (uChain π M (single (g*h) m))) =
      q (toFree π M a (uChain π M (single g m))) +
      q (toFree π M a (uChain π M (single h (M.ρ (freeMap π g)⁻¹ m))))
    rw [u_single,u_single,u_single,map_mul,toFree_crossed,map_add]
    rfl
  have he : q = v := by
    apply free_crossed (freeMap π) M _ _ (quotient_crossed _ _) hc
    intro i m
    change q (single _ _) = q (toFree π M a (uChain π M (single (FreeGroup.of i) m)))
    rw [u_single,← show gen i = unit (FreeGroup α) (FreeGroup.of i) from rfl,toFree_gen]
  exact DFunLike.congr_fun he z

end Parafree.Pro.Homology.Cover
