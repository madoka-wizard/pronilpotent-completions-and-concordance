module

public import Parafree.SeparatedCover
public import Parafree.ParafreeHeight
public import Parafree.ParafreeCoherence
import Lean.Elab.Tactic.Omega

/-!
# Separated HNN covers for the geometric conclusions
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] {r : ℕ}

namespace Coherence

theorem subgroup_structure {χ : G →* Multiplicative ℤ} [IsFreeGroup χ.ker]
    (hr : ResiduallyP G 2) (he : Height.Restricted χ) (L : Subgroup G) (hl : L.FG) :
    IsFreeGroup L ∨ HasSplitCover L := by
  let _ := (Group.fg_iff_subgroup_fg L).mpr hl
  let ψ := χ.comp L.subtype
  have hf : IsFreeGroup ψ.ker := IsFreeGroup.ofMulEquiv (intersectionSwap χ.ker L).symm
  by_cases hn : ∀ x, ψ x = 1
  · have htop : ψ.ker = ⊤ := top_unique (fun x _ => MonoidHom.mem_ker.mpr (hn x))
    have h' : IsFreeGroup (⊤ : Subgroup L) := htop ▸ hf
    exact Or.inl (IsFreeGroup.ofMulEquiv Subgroup.topEquiv)
  obtain ⟨φ,⟨s⟩,hk⟩ := normalize ψ hn
  let _ : IsFreeGroup φ.ker := hk.symm ▸ hf
  have he' := he.of_injective _ L.subtype_injective s hk
  exact Or.inr (separated_cover s (Almost.on_subgroup hr L.subtype_injective) he')

end Coherence

open Coherence

theorem IsParafree.split_cover [Group.FG G] [Nontrivial G] (h : IsParafree G r) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ HasSplitCover H ∧
      ∀ L : Subgroup H, L.FG → IsFreeGroup L ∨ HasSplitCover L := by
  obtain ⟨H,hn,⟨a,ha⟩,χ,hχ,hf⟩ := h.free_kernel_cover Nat.prime_two
  let _ : H.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a Nat.prime_two.ne_zero)
  have he := Height.of_parafree h Nat.prime_two ha χ hχ
  have hr := Almost.on_subgroup (h.residuallyP 2 Nat.prime_two) H.subtype_injective
  exact ⟨H,inferInstance,separated_cover (Splitting.choose hχ) hr he,subgroup_structure hr he⟩

theorem IsParafree.hyperbolic_of_split [Group.FG G] (h : IsParafree G r)
    (hd : ∀ (L : Type u) [Group L], SplitHNN L → WordHyperbolic L) :
    LocallyHyperbolic G := by
  rcases subsingleton_or_nontrivial G with hs|ht
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hs.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact locallyHyperbolic_free G
  obtain ⟨H,_,_,hS⟩ := h.split_cover
  apply LocallyHyperbolic.of_finiteIndex (H := H)
  intro L hl
  let _ := (Group.fg_iff_subgroup_fg L).mpr hl
  rcases hS L hl with hf|⟨J,_,⟨P⟩⟩
  · exact wordHyperbolic_free L
  exact (hd J P).of_finiteIndex

theorem IsParafree.special_of_split [Group.FG G] (h : IsParafree G r)
    (he : ∀ (L : Type u) [Group L], SplitHNN L → VirtuallyCompactSpecial L) :
    VirtuallyCompactSpecial G := by
  rcases subsingleton_or_nontrivial G with hs|ht
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hs.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact (consequenceE_free G).1
  obtain ⟨H,_,⟨J,_,⟨P⟩⟩,_⟩ := h.split_cover
  exact ((he J P).of_finiteIndex (L := J)).of_finiteIndex (L := H)

end Parafree
