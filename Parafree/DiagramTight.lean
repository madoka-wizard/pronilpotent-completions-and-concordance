module

public import Parafree.DiagramCollapse
import Lean.Elab.Tactic.Omega

/-!
# The folding alternative for relative generating sets
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

def Tight (U : Subgroup G) (P : Finset G) (E : Finset (Edge G)) : Prop :=
  ∀ e b s, ¬Conflict U P E e b s

def Decrease (U V : Subgroup G) (P : Finset G) (n : ℕ) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, x*y⁻¹ ∉ U ∧
    ∃ (W : Subgroup G) (B : Finset G), Generates U W {x*y⁻¹} ∧ Generates W V B ∧ B.card < n

theorem Minimal.decrease (p : Minimal U V P n A E) (hn : ¬Tight U P E) :
    Decrease U V P n := by
  unfold Tight at hn
  push Not at hn
  obtain ⟨e,b,s,h⟩ := hn
  obtain ⟨x,hx,h₁⟩ := h.first_pin p
  obtain ⟨y,hy,h₂⟩ := h.second_pin p
  obtain ⟨w,hw⟩ := p.solution
  have hd := h.terminal_diff p.le hw
  rw [h₁,h₂,pos,pos] at hd
  have hn := h.distinct p
  rw [h₁,h₂,ne_eq,key_eq] at hn
  let W := Subgroup.closure ((U : Set G) ∪ {x*y⁻¹})
  have hg : Generates U W {x*y⁻¹} := by
    refine ⟨fun _ h => Subgroup.subset_closure (Or.inl h),
      fun _ h => Subgroup.subset_closure (Or.inr h),?_⟩
    exact fun hu h => (Subgroup.closure_le _).mpr (Set.union_subset hu h)
  have he : key W (e.pt (!s)) = key W (b.pt (!s)) := by
    rw [h₁,h₂,key_eq];exact hg.mem rfl
  have hv := hg.least p.le (Set.singleton_subset_iff.mpr hd)
  obtain ⟨B,hB,hc⟩ := (h.drop p.toPresents hg.le hv he).small
  have hl := folded_card (f := id) h.mem
  have hb := p.bound
  exact ⟨x,hx,y,hy,hn,W,B,hg,hB,by omega⟩

theorem Tight.unique (ht : Tight U P E) (he : e ∈ E) (hb : b ∈ E ∨ b.internal P)
    (s : Bool) (hl : e.tag = b.tag) (hk : key U (e.pt s) = key U (b.pt s)) : e = b :=
  Classical.byContradiction fun hn => ht e b s ⟨he,hb,hn,hl,hk⟩

theorem Minimal.external (p : Minimal U V P n A E) (he : e ∈ E) :
    ¬ e.internal P := by
  intro hi
  have hp : Presents U V P A (E.erase e) := by
    refine ⟨⟨fun i h s => p.ends _ (Finset.mem_of_mem_erase h) s,?_⟩,p.le,?_,?_⟩
    · intro C hc hb
      apply p.linked C hc
      intro i hm
      by_cases h : i = e
      · subst i
        obtain ⟨a,_,b,_,h₁,h₂,_⟩ := hi
        rw [h₁,h₂];exact iff_of_true (hc _) (hc _)
      exact hb _ (Finset.mem_erase.mpr ⟨h,hm⟩)
    · obtain ⟨w,hw⟩ := p.solution
      exact ⟨w,fun i h => hw i (Finset.mem_of_mem_erase h)⟩
    intro W hW w hw
    apply p.force hW w
    intro i hm
    by_cases h : i = e
    · subst i;rw [hi.value];exact W.one_mem
    exact hw _ (Finset.mem_erase.mpr ⟨h,hm⟩)
  have hl := Finset.card_erase_lt_of_mem he
  exact (not_le_of_gt hl) (p.minimal hp (hl.le.trans p.bound))

end Diagram

end Parafree.Coherence
