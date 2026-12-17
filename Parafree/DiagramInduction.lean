module

public import Parafree.DiagramPins
import Lean.Elab.Tactic.Omega

/-!
# Relative freeness at every minimum of the relative generator number
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

def missing (U : Subgroup G) (P : Finset G) : Finset (G × G) :=
  (P ×ˢ P).filter fun z => z.1 * z.2⁻¹ ∉ U

omit [IsFreeGroup G] in
theorem missing_lt {x y : G} (hx : x ∈ P) (hy : y ∈ P) (hn : x*y⁻¹ ∉ U)
    (hg : Generates U W {x*y⁻¹}) : (missing W P).card < (missing U P).card := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨h,fun hu => h' (hg.le hu)⟩
  intro h
  have hm : (x,y) ∈ missing U P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hn⟩
  exact (Finset.mem_filter.mp (h hm)).2 (hg.mem rfl)

omit [IsFreeGroup G] in
theorem fg_step_one {x : G} (hu : U.FG) (hg : Generates U W {x}) : W.FG := by
  rw [← hg.closure,Subgroup.closure_union,Subgroup.closure_eq]
  exact hu.sup ((Subgroup.fg_iff _).mpr ⟨{x},rfl,Set.finite_singleton _⟩)

variable {D₀ : Subgroup G} {α : G ≃* G} {Y : Finset G}

theorem extend_pinned (hr : ResiduallyP G 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hp : Pins U P)
    (hy : Generates U (step α U) Y) (hm : Optimum α D₀ Y.card) :
    Extends U (step α U) Y := by
  generalize he : (missing U P).card = n
  induction n using Nat.strong_induction_on generalizing U Y with
  | h n ih =>
    have : Group.FG (step α U) := (Group.fg_iff_subgroup_fg _).mpr (step_fg α hu)
    rcases alternative hr hp hy (hm _ hu hd) with h|h
    · exact h
    obtain ⟨x,hx,y,hy',hn,W,B,hg,hb,hc⟩ := h
    apply reduce_one hr hg hb hu hd hy hm hc
    obtain ⟨S,hS,hcard,hgen,_⟩ := prefix_extensions hg hb hu hd hm hc
    rw [← hS]
    have hl := missing_lt hx hy' hn hg
    exact ih _ (he ▸ hl) (fg_step_one hu hg) (hd.trans hg.le) (hp.inc hx hy' hg)
      hgen (hcard.symm ▸ hm) rfl

theorem relative_freeness (hr : ResiduallyP G 2)
    (hu : U.FG) (hd : D₀ ≤ U)
    (hy : Generates U (step α U) Y) (hm : Optimum α D₀ Y.card) :
    Extends U (step α U) Y := by
  obtain ⟨P,hP⟩ := pins_exist hu
  exact extend_pinned hr hu hd hP hy hm

end Diagram

end Parafree.Coherence
