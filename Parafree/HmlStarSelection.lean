module

public import Parafree.HmlSliceLemmaTwo
public import Parafree.HmlDeltaMarked
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## All choices in Lemma 8.1 made together
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical
open Fractions

variable {G : Type} [Group G] {p : ℕ}

theorem select [Group.FG G] [Nontrivial G] {α : Type}
    {e : G →* Limit.Free α p} (he : Function.Injective e) (hp : p.Prime) :
    ∃ (T : Tower G) (M : Model G p) (P : System T M) (A : Family M.act)
      (m : ℕ) (L : Window P m) (R : Prepared L A), Slice.Conclusion L p ∅ ∧
      ∃ (E : Extension L.W.char.ker R.cocycle.Vertex) (j : Large G → E.X),
        Function.Injective j ∧
        (∀ C, inside L.W.char C ≠ ⊥ ∧
            ∀ y, inside L.W.char C ≤ stabilizer L.W.char.ker y ↔ y = j C) ∧
        (∀ C, stabilizer L.W.char.ker (j C) = inside L.W.char C) ∧
        (∀ (a : L.W.char.ker) (C : Large G), j (kernelInclusion L.W.char a • C) = a • j C) ∧
        ∀ y ∉ Set.range j, IsCyclic (stabilizer L.W.char.ker y) := by
  obtain ⟨T,M,P,ht,⟨A⟩⟩ := finite_system he hp
  have hd : ∀ x ∈ (∅ : Finset M.D), x ∈ hull M.act ⊤ := by simp
  obtain ⟨m,L,R,hr⟩ := Pro.prepare_list P A ∅ hd
  refine ⟨T,M,P,A,m,L,R,Slice.conclusion L ((ht m).pindex hp) R.r R.reps ∅ hd hr,?_⟩
  exact lemma81 (Adic.rigid he hp) (Delta.residual hp he) R

end Parafree.Adic.Star

end
