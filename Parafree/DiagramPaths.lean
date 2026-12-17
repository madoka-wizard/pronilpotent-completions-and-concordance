module

public import Parafree.DiagramExtension
import Lean.Elab.Tactic.Omega

/-!
# Subdividing nonempty words into labelled edges
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

theorem Frame.path_spelling {x : FreeGroup (Letter G)}
    (hs : Dehn.Spells x n) (hx : x ≠ 1)
    (hf : Frame P A E) {a b : Node G} (ha : ok P A a) (hb : ok P A b)
    (hw : InGroup V E w)
    (hv : pos w a * IsFreeGroup.mulEquiv G x * (pos w b)⁻¹ ∈ V) :
    HasPath P A E V a b (IsFreeGroup.mulEquiv G x) := by
  induction hs generalizing A E a w with
  | nil => exact (hx rfl).elim
  | @cons l x n _ ih =>
    by_cases h : x = 1
    · rw [h,mul_one] at hv ⊢
      exact hf.single ha hb hw l hv
    obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset A
    obtain ⟨e,he,hb',hs⟩ := letter_edge a (.inr j) l
    have hAB : A ⊆ insert j A := Finset.subset_insert _ _
    have hj' : ok P (insert j A) (.inr j) := Finset.mem_insert_self _ _
    have hframe : Frame P (insert j A) (insert e E) := by
      refine hf.add_edge hAB (s := l.2) (he.symm ▸ ha) (hb'.symm ▸ hj') ?_
      intro k hk hk'
      rw [(Finset.mem_insert.mp hk).resolve_right hk']
      exact hb'
    let w' := Function.update w j (pos w a * e.symbol l.2)
    have hsame : ∀ i ∈ A, w' i = w i := by
      intro i hi
      have hne : i ≠ j := by rintro rfl;exact hj hi
      exact Function.update_of_ne hne _ _
    have hval : pos w' (.inr j) = pos w a * e.symbol l.2 := Function.update_self ..
    have hsol : InGroup V (insert e E) w' := by
      rw [insert_equiv l.2,Edge.read,he,hb',hval,ha.pos_congr hsame,mul_inv_cancel]
      exact ⟨hw.congr hf hsame,V.one_mem⟩
    rw [map_mul] at hv ⊢
    have hv' : pos w' (.inr j) * IsFreeGroup.mulEquiv G x * (pos w' b)⁻¹ ∈ V := by
      rw [hval,hs,hb.pos_congr hsame,mul_assoc (pos w a)]
      exact hv
    obtain ⟨B,F,hF,hc,hV,hforce⟩ := ih h hframe hj' (hb.mono hAB) hsol hv'
    refine ⟨B,F,hF,?_,hV,?_⟩
    · rw [Finset.card_insert_of_notMem hj] at hc
      have := Finset.card_insert_le e E
      omega
    intro W u h
    obtain ⟨h₁,h₂⟩ := hforce W u h
    rw [insert_equiv l.2,Edge.read,he,hb',hs] at h₁
    refine ⟨h₁.1,?_⟩
    simpa only [mul_assoc,inv_mul_cancel_left] using W.mul_mem h₁.2 h₂

theorem Frame.loop (hf : Frame P A E) (ho : 1 ∈ P) (hw : InGroup V E w)
    {x : G} (hx : x ∈ V) :
    ∃ (B : Finset ℕ) (F : Finset (Edge G)), Frame P B F ∧
      F.card + A.card ≤ E.card + B.card + 1 ∧ (∃ w, InGroup V F w) ∧
      ∀ (W : Subgroup G) (w : ℕ → G), InGroup W F w → InGroup W E w ∧ x ∈ W := by
  obtain ⟨x,rfl⟩ := (IsFreeGroup.mulEquiv G).surjective x
  by_cases h : x = 1
  · rw [h,map_one]
    exact ⟨A,E,hf,by omega,⟨w,hw⟩,fun W _ hu => ⟨hu,W.one_mem⟩⟩
  obtain ⟨n,hs⟩ := Dehn.exists_spelling x
  have hok : ok P A (.inl 1) := ho
  have res := hf.path_spelling hs h hok hok hw (by simpa [pos] using hx)
  simpa only [HasPath,pos,inv_one,mul_one,one_mul] using res

end Diagram

end Parafree.Coherence
