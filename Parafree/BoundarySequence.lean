module

public import Parafree.Boundary
public import Mathlib.GroupTheory.Finiteness
import Lean.Elab.Tactic.Omega

/-!
# The chain condition on boundary sizes

The same finite list of right translates of the labelled generator
boundaries represents a given derivative at every stage. Alignment
therefore prevents an infinite succession of strict refinements.
-/

@[expose] public section

namespace Parafree.Cuts

universe u v

variable {G : Type u} [Group G] {I : Type v}
variable {A : ℕ → Set G} (hA : ∀ n : ℕ, Almost (A n))

theorem common_expression (b : ℕ → I → G) (S : Finset G)
    (hs : Subgroup.closure (↑S : Set G) = ⊤)
    (h : ∀ g ∈ S, ∃ d : (I × G) →₀ ZMod 2, ∀ n,
      diff (hA n) g = d.mapDomain (position (b n))) (g : G) :
    ∃ d : (I × G) →₀ ZMod 2, ∀ n, diff (hA n) g = d.mapDomain (position (b n)) := by
  let shift (g : G) (q : I × G) := (q.1,q.2*g)
  have he (n : ℕ) (g : G) (d : (I × G) →₀ ZMod 2) :
      (d.mapDomain (position (b n))).mapDomain (· * g) =
        (d.mapDomain (shift g)).mapDomain (position (b n)) := by
    rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    apply Finsupp.mapDomain_congr
    intro q _
    exact mul_assoc _ _ _
  have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hs]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact ⟨0,fun _ => by rw [diff_one,Finsupp.mapDomain_zero]⟩
  | mul g t _ _ ih ih' =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨d,hd⟩ := ih'
    exact ⟨a + d.mapDomain (shift g⁻¹), fun n => by
      rw [diff_mul,ha,hd,he,Finsupp.mapDomain_add]⟩
  | inv g _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨0 - a.mapDomain (shift g),fun n => by
      rw [diff_inv,ha,he,Finsupp.mapDomain_sub,Finsupp.mapDomain_zero]⟩

include hA in
theorem boundary_sequence (S : Finset G) (hs : Subgroup.closure (↑S : Set G) = ⊤)
    (hc : ∀ s ∈ S, ∀ n : ℕ, cost (A 0) s = cost (A n) s) :
    ∃ n : ℕ, ∀ g : G, ∃ m > n, cost (A n) g ≤ cost (A m) g := by
  classical
  let I := Σ s : S, ↥(diff (hA 0) s.val).support
  let e (n : ℕ) (s : S) :
      ↥(diff (hA 0) s.val).support ≃ ↥(diff (hA n) s.val).support :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,diff_card,diff_card]
                              exact hc _ s.property n)
  let b (n : ℕ) (i : I) := (e n i.1 i.2).val
  have hex (g : G) (hg : g ∈ S) : ∃ d : (I × G) →₀ ZMod 2, ∀ n,
      diff (hA n) g = d.mapDomain (position (b n)) := by
    let s : S := ⟨g,hg⟩
    refine ⟨∑ i : (diff (hA 0) s.val).support,
      Finsupp.single (⟨s,i⟩,1) (1 : ZMod 2),fun n => ?_⟩
    rw [diff_sum,Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single,position,b,mul_one]
    exact (Equiv.sum_comp (e n s) (fun j => Finsupp.single j.val (1 : ZMod 2))).symm
  obtain ⟨n,hn⟩ := align b
  refine ⟨n,fun g => ?_⟩
  obtain ⟨d,hd⟩ := common_expression hA b S hs hex g
  obtain ⟨m,hm,ha⟩ := hn d.support
  refine ⟨m,hm,?_⟩
  rw [← diff_card (hA n),← diff_card (hA m),hd,hd]
  exact support_le_of_align _ _ _ ha

end Parafree.Cuts
