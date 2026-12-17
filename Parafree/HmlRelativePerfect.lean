module

public import Parafree.HmlResidual
import Lean.Elab.Tactic.Omega

/-!
# Relative perfection by lifting the central quotient of the kernel
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic
open scoped commutatorElement

variable {G Q : Type} [Group G] [Group Q] {m : ℕ}

theorem perfect_kernel {q : G →* Q} (hq : Function.Surjective q)
    [Module.Free ℤ (Ab Q)] [Subsingleton (Surface.second ℤ Q)]
    (hk : q.ker ≤ commutator G) : ⁅(⊤ : Subgroup G),q.ker⁆ = q.ker := by
  let N := ⁅(⊤ : Subgroup G),q.ker⁆
  let p := QuotientGroup.mk' N
  have hc : ∀ k ∈ q.ker, p k ∈ Subgroup.center (G ⧸ N) := by
    intro k h
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [← commutatorElement_eq_one_iff_mul_comm]
    change ⁅p y,p k⁆ = 1
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) h)
  obtain ⟨d,hd⟩ := extend_central hq p hc
  refine le_antisymm (Subgroup.commutator_le_right _ _) ?_
  intro k h
  have hdk : d k = 1 := Abelianization.commutator_subset_ker d (hk h)
  exact (QuotientGroup.eq_one_iff k).mp ((hd k h).symm.trans (congrArg Subtype.val hdk))

theorem residual_comm (G : Type) [Group G] : residual G ≤ commutator G := by
  have h : residual G ≤ lowerCentral G 1 := iInf_le _ 1
  rwa [lowerCentral,Subgroup.top_lowerCentralSeries_one] at h

theorem Genus.perfect [Group.FG G] (h : Genus G m) :
    ⁅(⊤ : Subgroup G),residual G⁆ = residual G := by
  let _ := Central.parafreeAb h.parafree
  let _ := Central.parafree_zero h.parafree
  have hk : (reduceGroup G).ker = residual G := QuotientGroup.ker_mk' _
  have he := perfect_kernel (q := reduceGroup G) (QuotientGroup.mk'_surjective _)
    (hk.le.trans (residual_comm G))
  rwa [hk] at he

theorem Genus.finite_normal [Group.FG G] (h : Genus G m) :
    (residual G).IsFinitelyNormallyGenerated := by
  let _ := presentation_of_parafree h.parafree
  have e := finite_normal_kernel (q := reduceGroup G) (QuotientGroup.mk'_surjective _)
  rwa [reduceGroup,QuotientGroup.ker_mk'] at e

theorem le_residual_of_perfect {L : Subgroup G} (h : L ≤ ⁅(⊤ : Subgroup G),L⁆) :
    L ≤ residual G := by
  apply le_iInf
  intro n
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Subgroup.commutator_comm] at h
    exact h.trans (Subgroup.commutator_mono ih le_rfl)

/-- A finite certificate in both directions. No representation of the residual
kernel as a finite list is required to verify the right hand side. -/
theorem Genus.finite_certificate [Group.FG G] (h : Genus G m) (T : Set G) :
    T ⊆ residual G ↔ ∃ S : Set G, S.Finite ∧ T ⊆ Subgroup.normalClosure S ∧
      S ⊆ (⁅(⊤ : Subgroup G),Subgroup.normalClosure S⁆ : Subgroup G) := by
  constructor
  · intro ht
    obtain ⟨S,hS,e⟩ := h.finite_normal
    exact ⟨S,hS,by rwa [e],by rw [e,h.perfect,← e]; exact Subgroup.subset_normalClosure⟩
  · rintro ⟨S,_,ht,hs⟩ x hx
    exact le_residual_of_perfect (Subgroup.normalClosure_le_normal hs) (ht hx)

end Parafree.Pro.Homology.Revised
