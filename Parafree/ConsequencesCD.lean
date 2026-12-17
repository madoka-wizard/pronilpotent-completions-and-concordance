module

public import Parafree.BaumslagSolitar
public import Parafree.LocalHyperbolic

/-!
# Consequences C and D

The remaining geometric input is stated separately for finitely
generated groups admitting a free kernel of infinite rank.
-/

@[expose] public section

namespace Parafree

universe u

/-- The direction of Mutanguha's criterion used in §4. A lift of 1 in
the epimorphism acts on the kernel by an automorphism. -/
def MappingTorusCriterion : Prop :=
  ∀ (H : Type u) [Group H] [Group.FG H] (χ : H →* Multiplicative ℤ),
    Function.Surjective χ → IsFreeGroup χ.ker → ¬ Group.FG χ.ker →
      NoBS H → LocallyHyperbolic H

variable {G : Type u} [Group G] {r p : ℕ}

theorem IsParafree.free_small (h : IsParafree G r) (hr : r ≤ 1) :
    IsFreeGroup G := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst r
    have hs := subsingleton_of_isParafree_zero h
    let _ : Unique G := ⟨⟨1⟩,fun _ => hs.elim _ _⟩
    exact IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
  · have h1 : r = 1 := Nat.le_antisymm hr hpos
    subst r
    obtain ⟨e⟩ := nonempty_equiv_int_of_isParafree_one h
    exact IsFreeGroup.ofMulEquiv ((FreeGroup.mulEquivIntOfUnique (α := Unit)).trans e.symm)

theorem IsParafree.small_CD (h : IsParafree G r) (hr : r ≤ 1) :
    Coherent G ∧ LocallyHyperbolic G := by
  let _ := h.free_small hr
  exact ⟨coherent_free G, locallyHyperbolic_free G⟩

theorem IsParafree.hyperbolic_of_cover [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hr : 1 < r) (hp : p.Prime) (hc : HasFreeKernelCover G p) (hbs : NoBS G)
    (hm : MappingTorusCriterion.{u}) : LocallyHyperbolic G := by
  obtain ⟨H,hn,⟨a,ha⟩,χ,hχ,hf⟩ := hc
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)
  have hi := h.kernel_not_fg hr hp H ha χ hχ
  have hh := hm H χ hχ hf hi (hbs.of_injective H.subtype H.subtype_injective)
  exact hh.of_finiteIndex

theorem FreeKernelCoverTheorem.consequencesCD (hc : FreeKernelCoverTheorem.{u})
    [Group.FG G] (h : IsParafree G r)
    (hcy : CyclicCentralizers G) (hres : ∀ q : ℕ, q.Prime → ResiduallyP G q)
    (hm : MappingTorusCriterion.{u}) : Coherent G ∧ LocallyHyperbolic G := by
  rcases le_or_gt r 1 with hr | hr
  · exact h.small_CD hr
  rcases subsingleton_or_nontrivial G with ht | ht
  · let _ : Unique G := ⟨⟨1⟩,fun _ => ht.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact ⟨coherent_free G, locallyHyperbolic_free G⟩
  have hd := h.hyperbolic_of_cover hr Nat.prime_two (hc G r 2 h Nat.prime_two)
    (noBS_of_centralizers_residual hcy hres) hm
  exact ⟨hd.coherent,hd⟩

end Parafree
