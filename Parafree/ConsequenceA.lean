module

public import Parafree.Controlled
public import Parafree.Statements

/-!
# Consequence A and the upper bound in B from two covers

The only inputs about the kernels here are their freeness and the two
index conditions. All the homological calculations take place in the
original group G.
-/

@[expose] public section

namespace Parafree

open CategoryTheory Relative Bounds

universe u

variable {G : Type u} [Group G] {r p : ℕ}

theorem IsParafree.controlled_cover [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (hc : HasFreeKernelCover G p) :
    ∃ (H : Subgroup G) (a : ℕ), H.index = p ^ a ∧
      Controlled (asRep ZCoeff G (Perm ZCoeff.{u} H)) := by
  obtain ⟨H, hn, ⟨a, ha⟩, χ, hχ, hf⟩ := hc
  let s := Splitting.choose hχ
  have hs := h.integralShift_injective hp H ha s
  let _ : IsFreeGroup (Splitting.ambientKernel χ) :=
    IsFreeGroup.ofMulEquiv (Splitting.ambientEquiv χ)
  exact ⟨H, a, ha, controlled_perm s.step (s.step_noFixed hs)⟩

theorem IsParafree.controlled_of_covers [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3) :
    Controlled (Rep.trivial ZCoeff.{u} G ZCoeff.{u}) := by
  obtain ⟨H, a, ha, cH⟩ := h.controlled_cover Nat.prime_two h₂
  obtain ⟨J, b, hb, cJ⟩ := h.controlled_cover Nat.prime_three h₃
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a (by decide))
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b (by decide))
  have hc : Nat.Coprime H.index J.index := by
    rw [ha,hb]
    exact ((show Nat.Coprime 2 3 from by decide).pow_left a).pow_right b
  exact Bounds.coprime hc cH cJ

theorem IsParafree.homology_of_two_covers [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3) :
    IntegralHomologyVanishes G :=
  (h.controlled_of_covers h₂ h₃).homology

theorem IsParafree.cd_le_two_of_covers [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3) :
    projectiveDimension (Rep.trivial ZCoeff.{u} G ZCoeff.{u}) ≤ (2 : ℕ) :=
  (projectiveDimension_le_iff _ 2).mpr (h.controlled_of_covers h₂ h₃).dimension

theorem homology_subsingleton (G : Type u) [Group G] [Subsingleton G] :
    IntegralHomologyVanishes G := by
  classical
  rintro (_|n) hn
  · omega
  · exact isZero_groupHomology_succ_of_subsingleton _ n

theorem FreeKernelCoverTheorem.consequenceA (hc : FreeKernelCoverTheorem.{u})
    [Group.FG G] (h : IsParafree G r) : IntegralHomologyVanishes G := by
  rcases subsingleton_or_nontrivial G with ht | ht
  · exact homology_subsingleton G
  · exact h.homology_of_two_covers (hc G r 2 h Nat.prime_two) (hc G r 3 h Nat.prime_three)

theorem IsParafree.homology_of_rank_le_one [Group.FG G] (h : IsParafree G r) (hr : r ≤ 1) :
    IntegralHomologyVanishes G := by
  rcases subsingleton_or_nontrivial G with ht | ht
  · exact homology_subsingleton G
  · exact h.homology_of_two_covers (hasFreeKernelCover_of_isParafree_rank_le_one h hr _)
      (hasFreeKernelCover_of_isParafree_rank_le_one h hr _)

end Parafree
