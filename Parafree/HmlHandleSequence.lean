module

public import Parafree.HmlHandleFixed

/-!
# Iterating the actual quotient constructions on finitely many disjoint circles
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {K : Type} [TopologicalSpace K] {n : ℕ}

def finish (n : ℕ) (M : MarkedSpace K) (L : Family n M.space)
    (c : Fin n → C(LoopSphere,K)) (w : Width × Round 3)
    (P : Placed L M.mark c w) : MarkedSpace K :=
  match n with
  | 0 => M
  | n+1 => finish n (M.next P) (rest L) (c ∘ Fin.succ) w P.tail

theorem finish_embedding (M : MarkedSpace K) (L : Family n M.space)
    (c : Fin n → C(LoopSphere,K)) (w : Width × Round 3)
    (P : Placed L M.mark c w) (h : IsEmbedding M.mark) :
    IsEmbedding (finish n M L c w P).mark := by
  induction n generalizing M with
  | zero => exact h
  | succ n ih =>
    exact ih (M.next P) (rest L) (c ∘ Fin.succ) P.tail (P.embedded h)

def instructions {α : Type} [TopologicalSpace α] (b : C(K,α)) (o : K) (c : Fin n → C(LoopSphere,K)) (x : LoopSphere)
    (r : ∀ i, Path (c i x) o) :=
  range fun i => FundamentalGroup.map b o (loopClass (c i) x (once x) (r i))

theorem finish_group (M : MarkedSpace K) (L : Family n M.space)
    (c : Fin n → C(LoopSphere,K)) (w : Width × Round 3)
    (P : Placed L M.mark c w) (o : K) (x : LoopSphere) (r : ∀ i, Path (c i x) o) :
    let R := finish n M L c w P
    ∃ f : FundamentalGroup M.space (M.mark o) →* FundamentalGroup R.space (R.mark o),
      KillsExactly f (instructions M.mark o c x r) ∧
      f.comp (FundamentalGroup.map M.mark o) = FundamentalGroup.map R.mark o := by
  induction n generalizing M with
  | zero =>
    refine ⟨MonoidHom.id _,⟨Function.surjective_id,?_⟩,rfl⟩
    erw [instructions,range_eq_empty,Subgroup.normalClosure_empty,MonoidHom.ker_id]
  | succ n ih =>
    let m := M.next P
    obtain ⟨t,ht,he⟩ := P.step M.basis o x (r 0)
    obtain ⟨u,hu,hk⟩ := ih m (rest L) (c ∘ Fin.succ) P.tail (fun i => r i.succ)
    let v (i : Fin (n+1)) := FundamentalGroup.map M.mark o
      (loopClass (c i) x (once x) (r i))
    have hd : instructions M.mark o c x r = {v 0} ∪ range (v ∘ Fin.succ) := by
      change range v = _
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j,rfl⟩
      rintro (h | ⟨i,rfl⟩)
      · exact ⟨0,h.symm⟩
      exact ⟨i.succ,rfl⟩
    have ha : t '' range (v ∘ Fin.succ) =
        instructions m.mark o (c ∘ Fin.succ) x (fun i => r i.succ) := by
      rw [← range_comp]
      apply congrArg range
      funext i
      exact DFunLike.congr_fun he _
    refine ⟨u.comp t,?_,?_⟩
    · rw [hd]
      apply ht.next
      erw [ha]
      exact hu
    erw [MonoidHom.comp_assoc,he]
    exact hk

end Handle

end Parafree.Pro.Homology.Transport

end

