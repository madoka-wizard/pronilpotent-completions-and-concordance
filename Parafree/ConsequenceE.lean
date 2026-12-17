module

public import Parafree.FreeSpecial
public import Parafree.ConsequencesCD

/-!
# Consequence E

The remaining specialness input is Linton's theorem on finitely
generated hyperbolic free-by-cyclic groups. Descent of specialness and
the entire linearity argument are proved within the development.
-/

@[expose] public section

namespace Parafree

universe u

/-- Only the case of the corollary used for the covering group. -/
def HyperbolicFreeByCyclicSpecial : Prop :=
  ∀ (H : Type u) [Group H] [Group.FG H] (χ : H →* Multiplicative ℤ),
    Function.Surjective χ → IsFreeGroup χ.ker → WordHyperbolic H → VirtuallyCompactSpecial H

variable {G : Type u} [Group G] {p r : ℕ}

theorem LocallyHyperbolic.special_of_cover [Group.FG G] (h : LocallyHyperbolic G)
    (hp : p.Prime) (hc : HasFreeKernelCover G p) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    VirtuallyCompactSpecial G := by
  obtain ⟨H,hn,⟨a,ha⟩,χ,hχ,hf⟩ := hc
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)
  exact (hs H χ hχ hf (h H ((Group.fg_iff_subgroup_fg H).mp inferInstance))).of_finiteIndex

theorem FreeKernelCoverTheorem.consequenceE (hc : FreeKernelCoverTheorem.{u})
    [Group.FG G] (h : IsParafree G r) (hd : LocallyHyperbolic G)
    (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    VirtuallyCompactSpecial G ∧ IntegrallyLinear G := by
  rcases subsingleton_or_nontrivial G with ht | ht
  · let _ : Unique G := ⟨⟨1⟩,fun _ => ht.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact consequenceE_free G
  have he := hd.special_of_cover Nat.prime_two (hc G r 2 h Nat.prime_two) hs
  exact ⟨he, he.integrallyLinear⟩

end Parafree
