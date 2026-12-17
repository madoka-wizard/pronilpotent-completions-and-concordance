module

public import Parafree.ProRelativeImage
import Lean.Elab.Tactic.Omega

/-!
# Local tree lemma in affine form, including the simultaneous finite list
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}

theorem Compatible.local_tree [Group.FG G] [Nontrivial G] (h : Compatible e M)
    (H : Subgroup G) (E : Finset M.D) (hE : ∀ x ∈ E, x ∈ hull M.act ⊤) :
    ∃ (T : Tower G) (S : System T M) (m : ℕ) (L : Window S m)
      (r : (G ⧸ T.H m) → G),
      (∀ g, ∃ t, ∃ a ∈ T.H m, g = a*r t) ∧ IsFreeGroup L.W.char.ker ∧
      OpenAt p e (T.H m) ∧
      Nonempty (AffineImage (kernelInclusion L.W.char) (dClosure M.act H)) ∧
      ∀ x ∈ E, x ∈ S.ring 0 m ∧ ∀ t, L.Ready (x * M.act (r t)⁻¹) := by
  obtain ⟨A⟩ := h.family
  obtain ⟨B⟩ := relative_family M.act H
  obtain ⟨T,S,m,L,R,hf,ho,hr⟩ := h.prepare_list (B.join A) E hE
  exact ⟨T,S,m,L,R.r,R.reps,hf,ho,⟨relative_image R⟩,hr⟩

theorem Compatible.local_image [Group.FG G] [Nontrivial G] (h : Compatible e M)
    (H : Subgroup G) :
    ∃ (U : Subgroup G) (_ : U.Normal) (_ : U.FiniteIndex) (χ : U →* Multiplicative ℤ),
      OpenAt p e U ∧ Function.Surjective χ ∧ IsFreeGroup χ.ker ∧
        Nonempty (AffineImage (kernelInclusion χ) (dClosure M.act H)) := by
  obtain ⟨T,S,m,L,r,_,hf,ho,hi,_⟩ := h.local_tree H ∅ (by simp)
  exact ⟨T.H m,T.open_normal _,T.index _,L.W.char,ho,L.W.surjective L.onto,hf,hi⟩

end Parafree.Pro
