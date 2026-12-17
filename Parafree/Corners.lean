module

public import Parafree.OptimalCuts
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
# Submodularity and strictness for crossing cuts
-/

@[expose] public section

namespace Parafree.Cuts

universe u

variable {G : Type u} [Group G] {A B : Set G}

/-- A crossing gives a strict decrease in some direction. -/
theorem corner_inequalities (ha : Almost A) (hb : Almost B)
    (hx : (A ∩ Bᶜ).Nonempty) (hy : (Aᶜ ∩ B).Nonempty) :
    (∀ g, cost (A ∩ B) g + cost (Aᶜ ∩ Bᶜ) g ≤ cost A g + cost B g) ∧
    ∃ g, cost (A ∩ B) g + cost (Aᶜ ∩ Bᶜ) g < cost A g + cost B g := by
  have h₁ (g : G) : boundary (A ∩ B) g ∪ boundary (Aᶜ ∩ Bᶜ) g ⊆
      boundary A g ∪ boundary B g := by
    intro x h
    simp only [Set.mem_union, mem_boundary, Set.mem_inter_iff, Set.mem_compl_iff] at h ⊢
    tauto
  have h₂ (g : G) : (boundary (A ∩ B) g ∩ boundary (Aᶜ ∩ Bᶜ) g).ncard ≤
      (boundary A g ∩ boundary B g).ncard := by
    apply Set.ncard_le_ncard _ ((ha g).inter_of_left _)
    intro x h
    simp only [mem_boundary, Set.mem_inter_iff, Set.mem_compl_iff] at h ⊢
    tauto
  have left (g : G) := Set.ncard_union_add_ncard_inter _ _
    (ha.inter hb g) (ha.compl.inter hb.compl g)
  have right (g : G) := Set.ncard_union_add_ncard_inter _ _ (ha g) (hb g)
  constructor
  · intro g
    simp only [cost,← left g,← right g]
    exact Nat.add_le_add (Set.ncard_le_ncard (h₁ g) ((ha g).union (hb g))) (h₂ g)
  · obtain ⟨x,hxa,hxb⟩ := hx
    obtain ⟨y,hya,hyb⟩ := hy
    let g := x⁻¹*y
    have e : x*g = y := mul_inv_cancel_left _ _
    have hlt : boundary (A ∩ B) g ∪ boundary (Aᶜ ∩ Bᶜ) g ⊂
        boundary A g ∪ boundary B g := by
      refine ⟨h₁ g,fun h => ?_⟩
      have h' := h (show x ∈ boundary A g ∪ boundary B g from
        Or.inl (fun he => hya (e ▸ he.mp hxa)))
      simp only [Set.mem_union,mem_boundary,Set.mem_inter_iff,Set.mem_compl_iff,e] at h' hxb hya
      tauto
    refine ⟨g,?_⟩
    simp only [cost,← left g,← right g]
    exact Nat.add_lt_add_of_lt_of_le (Set.ncard_lt_ncard hlt ((ha g).union (hb g))) (h₂ g)

def Nested (A B : Set G) : Prop :=
  ¬ (A ∩ B).Nonempty ∨ ¬ (A ∩ Bᶜ).Nonempty ∨
    ¬ (Aᶜ ∩ B).Nonempty ∨ ¬ (Aᶜ ∩ Bᶜ).Nonempty

omit [Group G] in
theorem Nested.symm (h : Nested A B) : Nested B A := by
  unfold Nested at *
  rw [Set.inter_comm B A, Set.inter_comm B Aᶜ,Set.inter_comm Bᶜ A,Set.inter_comm Bᶜ Aᶜ]
  tauto

omit [Group G] in
theorem Nested.compl_right (h : Nested A B) : Nested A Bᶜ := by
  unfold Nested at *
  rw [compl_compl]
  tauto

omit [Group G] in
theorem Nested.compl_left (h : Nested A B) : Nested Aᶜ B :=
  h.symm.compl_right.symm

omit [Group G] in
theorem infinite_corners (h : A.Infinite) (hc : Aᶜ.Infinite)
    (k : B.Infinite) (kc : Bᶜ.Infinite) :
    ((A ∩ B).Infinite ∧ (Aᶜ ∩ Bᶜ).Infinite) ∨
    ((A ∩ Bᶜ).Infinite ∧ (Aᶜ ∩ B).Infinite) := by
  have step (P Q R : Set G) (hp : P.Infinite) (he : P ⊆ Q ∪ R) :
      Q.Infinite ∨ R.Infinite := by
    by_contra! h'
    exact hp ((h'.1.union h'.2).subset he)
  have h₁ := step A (A ∩ B) (A ∩ Bᶜ) h (by intro x; simp)
  have h₂ := step Aᶜ (Aᶜ ∩ B) (Aᶜ ∩ Bᶜ) hc (by intro x; simp)
  have h₃ := step B (A ∩ B) (Aᶜ ∩ B) k (by intro x; simp; tauto)
  have h₄ := step Bᶜ (A ∩ Bᶜ) (Aᶜ ∩ Bᶜ) kc (by intro x; simp; tauto)
  tauto

structure Admissible (D : Set (Set G)) : Prop where
  almost : ∀ A ∈ D, Almost A
  large : ∀ A ∈ D, A.Infinite
  compl : ∀ A ∈ D, Aᶜ ∈ D
  inter : ∀ A ∈ D, ∀ B ∈ D, (A ∩ B).Infinite → (Aᶜ ∩ Bᶜ).Infinite → A ∩ B ∈ D

variable {D : Set (Set G)}

theorem Stage.nested (C : Stage D) (hc : ∀ g, C.same g) (hd : Admissible D)
    (ha : A ∈ C.cuts) (hb : B ∈ C.cuts) : Nested A B := by
  have comp {P : Set G} (hp : P ∈ C.cuts) : Pᶜ ∈ C.cuts :=
    (C.stable hp hp (hd.compl _ (C.sub hp)) (C.sub hp)
      (fun g => by rw [cost_compl])).1
  have aux {P Q : Set G} (hp : P ∈ C.cuts) (hq : Q ∈ C.cuts)
      (h : (P ∩ Q).Infinite ∧ (Pᶜ ∩ Qᶜ).Infinite) : Nested P Q := by
    by_contra hn
    simp only [Nested,not_or,not_not] at hn
    have hp' := C.sub hp
    have hq' := C.sub hq
    obtain ⟨h₁,g,hg⟩ := corner_inequalities (hd.almost _ hp') (hd.almost _ hq')
      hn.2.1 hn.2.2.1
    have hpq := hd.inter P hp' Q hq' h.1 h.2
    have hpq' := hd.inter _ (hd.compl _ hp') _ (hd.compl _ hq') h.2 (by simpa using h.1)
    obtain ⟨h₃,h₄⟩ := C.stable hp hq hpq hpq' h₁
    rw [hc g _ h₃ _ hp,hc g _ h₄ _ hq] at hg
    exact (lt_irrefl _ hg)
  rcases infinite_corners (hd.large _ (C.sub ha)) (hd.large _ (C.sub (comp ha)))
      (hd.large _ (C.sub hb)) (hd.large _ (C.sub (comp hb))) with h | h
  · exact aux ha hb h
  simpa using (aux ha (comp hb) (by simpa using h)).compl_right

end Parafree.Cuts
