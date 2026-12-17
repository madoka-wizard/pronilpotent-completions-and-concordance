module

public import Parafree.Flip
import Lean.Elab.Tactic.Omega

/-!
# The action on the tree of orientations
-/

@[expose] public section

namespace Parafree

universe u v

open MulAction

theorem RootedTree.edge_ext {V : Type v} (T : RootedTree V) {e f : T.Edge}
    (hs : T.src e = T.src f) (ht : T.dst e = T.dst f) : e = f := by
  apply Subtype.ext
  have he := T.closer _ e.property
  have hf := T.closer _ f.property
  unfold src at hs
  unfold dst at ht
  split_ifs at hs ht with hx hy
  · exact ht
  · rw [hs] at he
    rw [ht] at he
    exact False.elim (he.not_ge hf.le)
  · rw [ht,hs] at he
    exact False.elim (he.not_ge hf.le)
  · exact hs

theorem RootedTree.edge_action {G : Type u} [Group G] {V : Type v} [MulAction G V]
    (T : RootedTree V) (R : V → V → Prop)
    (he : ∀ e : T.Edge, R (T.src e) (T.dst e))
    (hr : ∀ x y, R x y → ∃ e : T.Edge, T.src e = x ∧ T.dst e = y)
    (hm : ∀ x y, R x y → ∀ g : G, R (g • x) (g • y))
    (hf : ∀ x y, R x y → ∀ g : G, g • x = x → g • y = y → g = 1) :
    ∃ _ : MulAction G T.Edge, T.Compatible G ∧ ∀ e : T.Edge, stabilizer G e = ⊥ := by
  choose move hs ht using fun (g : G) (e : T.Edge) => hr _ _ (hm _ _ (he e) g)
  let act : MulAction G T.Edge :=
    { smul := move
      one_smul := fun e => T.edge_ext (e := move 1 e) (f := e) (by rw [hs,one_smul]) (by rw [ht,one_smul])
      mul_smul := fun g k e => T.edge_ext (e := move (g*k) e) (f := move g (move k e))
        (by rw [hs,hs,hs,mul_smul]) (by rw [ht,ht,ht,mul_smul]) }
  refine ⟨act,⟨hs,ht⟩,fun e => (Subgroup.eq_bot_iff_forall _).mpr ?_⟩
  intro g hg
  have h : move g e = e := mem_stabilizer_iff.mp hg
  exact hf _ _ (he e) g ((hs _ _).symm.trans (congrArg T.src h))
    ((ht _ _).symm.trans (congrArg T.dst h))

namespace Cuts.Orientation

variable {G : Type u} [Group G] {A : Set G} {h : WallSystem A}

theorem Down.ne_root {x y : Orientation h} (e : Down x y) : x ≠ root h := by
  rintro rfl
  obtain ⟨s,hs,_⟩ := e
  exact hs Iff.rfl

theorem tree (h : WallSystem A) (hf : NoFiniteSubgroups G) :
    ∃ (T : RootedTree (Orientation h)) (_ : MulAction G T.Edge),
      T.Compatible G ∧ ∀ e : T.Edge, stabilizer G e = ⊥ := by
  classical
  have parent_ex (x : Orientation h) : ∃ y, x ≠ root h → Down x y := by
    by_cases hn : x = root h
    · exact ⟨x,fun h => False.elim (h hn)⟩
    obtain ⟨w,hw⟩ := down_exists hf _ hn
    exact ⟨w,fun _ => hw⟩
  choose p hp using parent_ex
  let T : RootedTree (Orientation h) :=
    { root := root h
      parent := p
      depth := depth
      closer := fun x hx => (hp x hx).closer
      forward := fun x => decide (Arrow (p x) x) }
  refine ⟨T,T.edge_action Arrow ?_ ?_ (fun _ _ e => e.smul) (fun _ _ e => e.free)⟩
  · intro e
    by_cases he : Arrow (p e.val) e.val
    · simp [T,RootedTree.src,RootedTree.dst,he]
    have h' := (hp _ e.property).directed.resolve_right he
    simpa [T,RootedTree.src,RootedTree.dst,he] using h'
  · intro x y he
    rcases he.down with hd | hd
    · have hxy := (hp _ hd.ne_root).unique hd
      have hn : ¬ Arrow y x := he.asymm
      exact ⟨⟨x,hd.ne_root⟩,by simp [T,RootedTree.src,hxy,hn],
        by simp [T,RootedTree.dst,hxy,hn]⟩
    · have hyx := (hp _ hd.ne_root).unique hd
      exact ⟨⟨y,hd.ne_root⟩,by simp [T,RootedTree.src,hyx,he],
        by simp [T,RootedTree.dst,hyx,he]⟩

end Cuts.Orientation

end Parafree
