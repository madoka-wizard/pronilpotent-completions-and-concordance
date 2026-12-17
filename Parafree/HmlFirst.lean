module

public import Parafree.HmlLetters
import Lean.Elab.Tactic.Omega

/-!
# The isomorphism on first homology with all inflated coefficient modules
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp groupHomology

variable {α R Q : Type} [Group Q] [CommRing R] (π : P α →* Q) (M : Rep.{0} R Q)

theorem one_injective [Fintype α] [Fintype Q] (a : ∀ i, Coordinate π R i) :
    Function.Injective (uOne π M) := by
  have hz (x : H1 (freeRep π M)) (hx : uOne π M x = 0) : x = 0 := by
    induction x using H1_induction_on with
    | h z =>
      rw [u_pi,H1π_eq_zero_iff,coe_mapCycles₁] at hx
      rw [H1π_eq_zero_iff,← quotient_zero (freeMap π) M,toFree_u π M a,
        (crossed_iff π M _).mp (toFree_crossed π M a) _ hx,map_zero]
  intro x y he
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,he,sub_self]))

variable {p e : ℕ} [Fact p.Prime] (hp : IsPGroup p Q) (V : Rep.{0} (ZMod (p^e)) Q)

include hp in
theorem one_surjective [Fintype α] [Fintype Q] (a : ∀ i, Coordinate π (ZMod (p^e)) i) :
    Function.Surjective (uOne π V) := by
  intro x
  induction x using H1_induction_on with
  | h z =>
    let w := toFree π V a z.val
    have hz : z.val - uChain π V w ∈ boundaries₁ (Rep.res π V) := by
      rw [← quotient_zero,map_sub,sub_eq_zero,u_toFree,normalForm_mod π hp V a z.val]
    have hw : w ∈ cycles₁ (freeRep π V) := by
      have hh := boundaries₁_le_cycles₁ (Rep.res π V) hz
      have hm : uChain π V w ∈ cycles₁ (Rep.res π V) := by
        simpa only [sub_sub_cancel] using (cycles₁ (Rep.res π V)).sub_mem z.property hh
      change d₁₀ (freeRep π V) w = 0
      rw [← d_u]
      exact hm
    refine ⟨H1π _ ⟨w,hw⟩,?_⟩
    rw [u_pi,eq_comm,H1π_eq_iff]
    exact hz

include hp in
/-- No finiteness hypothesis on the coefficient module V. -/
theorem first_homology [Finite α] [Finite Q] : Function.Bijective (uOne π V) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite Q
  let a := fun i => (coordinate hp π e i).some
  exact ⟨one_injective π V a,one_surjective π hp V a⟩

end Parafree.Pro.Homology.Cover
