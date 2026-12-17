module

public import Parafree.HmlCoordinate
import Lean.Elab.Tactic.Omega

/-!
# Normal form of a one-chain modulo boundaries with inflated coefficients
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open Finsupp groupHomology

variable {α R Q A : Type} [Group Q] [CommRing R] [AddCommGroup A]

section Arbitrary

variable {G : Type} [Group G] (π : G →* Q) (M : Rep.{0} R Q)

theorem crossed_iff (w : (G →₀ M) →+ A) : Crossed π M w ↔
    ∀ z ∈ boundaries₁ (Rep.res π M), w z = 0 := by
  have hd (g h : G) (m : M) :
      d₂₁ (Rep.res π M) (single (g,h) m) =
        single h (M.ρ (π g)⁻¹ m) - single (g*h) m + single g m := by
    rw [d₂₁_single]
    simp only [MonoidHom.comp_apply,map_inv]
  constructor
  · intro hw x hx
    obtain ⟨y,rfl⟩ := hx
    change w (d₂₁ (Rep.res π M) y) = 0
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add z t hz ht => rw [map_add,map_add,hz,ht,add_zero]
    | single t m =>
      obtain ⟨g,h⟩ := t
      rw [hd,map_add,map_sub,hw]
      abel
  · intro h g k m
    have hu := h (d₂₁ (Rep.res π M) (single (g,k) m)) ⟨_,rfl⟩
    rw [hd,map_add,map_sub] at hu
    have h' : w (single g m) + w (single k (M.ρ (π g)⁻¹ m)) -
        w (single (g*k) m) = 0 := by
      rw [← hu]
      abel
    exact (sub_eq_zero.mp h').symm

def quotient : (G →₀ M) →+ ((G →₀ M) ⧸ boundaries₁ (Rep.res π M)) :=
  (boundaries₁ (Rep.res π M)).mkQ.toAddMonoidHom

theorem quotient_zero (z : G →₀ M) :
    quotient π M z = 0 ↔ z ∈ boundaries₁ (Rep.res π M) := Submodule.Quotient.mk_eq_zero (boundaries₁ (Rep.res π M))

theorem quotient_crossed : Crossed π M (quotient π M) :=
  (crossed_iff _ _ _).mpr fun z => (quotient_zero π M z).mpr

end Arbitrary

variable (π : P α →* Q) (M : Rep.{0} R Q)
variable [Fintype α] [Fintype Q] (a : ∀ i, Coordinate π R i)

def normalForm : (P α →₀ M) →+ (P α →₀ M) :=
  AddMonoidHom.mk' (fun z => ∑ i, single (gen i) ((a i).linear M z))
    (fun z t => by simp only [map_add,single_add,Finset.sum_add_distrib])

theorem normalForm_crossed : Crossed π M (normalForm π M a) := by
  intro g h m
  have ht (i : α) : (a i).linear M (single (g*h) m) =
      (a i).linear M (single g m) + (a i).linear M (single h (M.ρ (π g)⁻¹ m)) :=
    (a i).crossed M g h m
  change (∑ i, single (gen i) ((a i).linear M (single (g*h) m))) =
    (∑ i, single (gen i) ((a i).linear M (single g m))) +
      ∑ i, single (gen i) ((a i).linear M (single h (M.ρ (π g)⁻¹ m)))
  simp only [ht,single_add,Finset.sum_add_distrib]

theorem normalForm_gen (j : α) (m : M) : normalForm π M a (single (gen j) m) =
    single (gen j) m := by
  classical
  change (∑ i, single (gen i) ((a i).linear M (single (gen j) m))) = _
  rw [Finset.sum_eq_single j]
  · rw [(a j).self_linear]
  · intro i _ hi
    rw [(a i).other_linear M (Ne.symm hi),single_zero]
  · simp

section PrimePower

variable {p e : ℕ} [Fact p.Prime] (hp : IsPGroup p Q)
    (V : Rep.{0} (ZMod (p^e)) Q) (b : ∀ i, Coordinate π (ZMod (p^e)) i)

include hp in
theorem normalForm_mod (z : P α →₀ V) :
    quotient π V z = quotient π V (normalForm π V b z) := by
  let q := quotient π V
  let N := normalForm π V b
  let t := q - q.comp N
  have ht : Crossed π V t := by
    intro g h m
    have h₁ := quotient_crossed π V g h m
    have h₂ := (normalForm_crossed π V b).post π V q g h m
    change q (single (g*h) m) = _ at h₁
    dsimp only [t,AddMonoidHom.sub_apply]
    rw [h₁,h₂]
    abel
  have hz : ZeroOnLetters V t := by
    intro i m
    dsimp only [t,N,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply]
    rw [normalForm_gen,sub_self]
  have he (x : P α →₀ V) : p^e • t x = 0 := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod (p^e)) (p^e) x,
      ZMod.natCast_self,zero_smul,map_zero]
  exact sub_eq_zero.mp (unique_crossed π V hp e t ht hz he z)

include hp in
theorem boundary_iff (z : P α →₀ V) :
    z ∈ boundaries₁ (Rep.res π V) ↔ ∀ i, (b i).linear V z = 0 := by
  constructor
  · intro h i
    exact (crossed_iff π V _).mp ((b i).crossed V) z h
  · intro h
    rw [← quotient_zero,normalForm_mod π hp V b]
    have hn : normalForm π V b z = 0 := by
      change (∑ i, single (gen i) ((b i).linear V z)) = 0
      simp only [h,single_zero,Finset.sum_const_zero]
    rw [hn,map_zero]

end PrimePower

end Parafree.Pro.Homology.Cover
