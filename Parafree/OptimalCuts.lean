module

public import Parafree.BoundarySequence
import Lean.Elab.Tactic.Omega

/-!
# Optimal classes of almost invariant cuts
-/

@[expose] public section

namespace Parafree.Cuts

universe u

variable {G : Type u} [Group G]

/-- Retaining two cuts when extracting two new ones cannot increase
the sum of boundary sizes in any direction. -/
structure Stage (D : Set (Set G)) where
  cuts : Set (Set G)
  sub : cuts ⊆ D
  exists_mem : cuts.Nonempty
  stable : ∀ {A B P Q : Set G}, A ∈ cuts → B ∈ cuts → P ∈ D → Q ∈ D →
    (∀ g : G, cost P g + cost Q g ≤ cost A g + cost B g) → P ∈ cuts ∧ Q ∈ cuts

namespace Stage

variable {D : Set (Set G)} (C : Stage D)

def initial (h : D.Nonempty) : Stage D := ⟨D,Set.Subset.rfl,h,fun _ _ hp hq _ => ⟨hp,hq⟩⟩

def same (g : G) : Prop := ∀ A ∈ C.cuts, ∀ B ∈ C.cuts, cost A g = cost B g

def reduce (g : G) : Stage D where
  cuts := {A ∈ C.cuts | ∀ B ∈ C.cuts, cost A g ≤ cost B g}
  sub _ h := C.sub h.1
  exists_mem := by
    classical
    obtain ⟨A₀,h₀⟩ := C.exists_mem
    have h : ∃ n : ℕ, ∃ A ∈ C.cuts, cost A g = n := ⟨_,A₀,h₀,rfl⟩
    obtain ⟨A,ha,he⟩ := Nat.find_spec h
    exact ⟨A,ha,fun B hb => he.le.trans (Nat.find_min' h ⟨B,hb,rfl⟩)⟩
  stable := by
    intro A B P Q ha hb hp hq hs
    obtain ⟨hp',hq'⟩ := C.stable ha.1 hb.1 hp hq hs
    have e := hs g
    have ep := ha.2 P hp'
    have eq := hb.2 Q hq'
    exact ⟨⟨hp',fun B hB => le_trans (by omega : cost P g ≤ cost A g) (ha.2 _ hB)⟩,
      ⟨hq',fun A hA => le_trans (by omega : cost Q g ≤ cost B g) (hb.2 _ hA)⟩⟩

theorem same_reduce (g : G) : (C.reduce g).same g :=
  fun _ ha _ hb => le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)

theorem reduce_le (g : G) : (C.reduce g).cuts ⊆ C.cuts := fun _ h => h.1

theorem finite_stage (h : D.Nonempty) (S : Finset G) :
    ∃ B : Stage D, ∀ g ∈ S, B.same g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨initial h,by simp⟩
  | @insert g S _ ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B.reduce g,?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact B.same_reduce _
    exact fun A ha P hp => hB _ hs A ha.1 P hp.1

theorem worse {g : G} (h : ¬ C.same g) :
    ∃ A ∈ C.cuts, ∀ B ∈ (C.reduce g).cuts, cost B g < cost A g := by
  obtain ⟨B,hb⟩ := (C.reduce g).exists_mem
  have hex : ∃ A ∈ C.cuts, cost A g ≠ cost B g := by
    by_contra! h'
    exact h (fun A ha P hp => (h' _ ha).trans (h' _ hp).symm)
  obtain ⟨A,ha,hne⟩ := hex
  refine ⟨A,ha,fun P hp => ?_⟩
  rw [C.same_reduce _ _ hp B hb]
  exact lt_of_le_of_ne (hb.2 _ ha) hne.symm

theorem exists_optimal [Group.FG G] (h : D.Nonempty) (hd : ∀ A ∈ D, Almost A) :
    ∃ C : Stage D, ∀ g, C.same g := by
  classical
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
  obtain ⟨B,hB⟩ := finite_stage h S
  by_contra! hn
  choose dir hdir using hn
  let seq : ℕ → Stage D := Nat.rec B fun _ P => P.reduce (dir P)
  have succ (n : ℕ) : seq (n+1) = (seq n).reduce (dir (seq n)) := rfl
  have hanti : Antitone (fun n => (seq n).cuts) :=
    antitone_nat_of_succ_le fun n => (seq n).reduce_le _
  choose A ha hw using fun n => (seq n).worse (hdir _)
  have hb (n : ℕ) : A n ∈ B.cuts :=
    hanti (Nat.zero_le n) (ha n)
  have hal (n : ℕ) := hd _ (B.sub (hb n))
  obtain ⟨n,hs⟩ := boundary_sequence hal S hS
    (fun s he n => hB s he _ (hb 0) _ (hb n))
  obtain ⟨m,hm,hle⟩ := hs (dir (seq n))
  have hm' : A m ∈ (seq (n+1)).cuts := hanti hm (ha m)
  rw [succ] at hm'
  exact hle.not_gt (hw n _ hm')

end Stage

end Parafree.Cuts
