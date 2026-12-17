module

public import Parafree.Orientation
public import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
# Flipping a minimal side
-/

@[expose] public section

namespace Parafree.Cuts.Orientation

universe u

variable {G : Type u} [Group G] {A : Set G} {h : WallSystem A}
variable {v w z : Orientation h} {s t : G}

structure Flip (v w : Orientation h) (s : G) : Prop where
  change : s ∈ v.val ↔ s ∉ w.val
  same : ∀ t, t ≠ s → (t ∈ v.val ↔ t ∈ w.val)

theorem Flip.symm (e : Flip v w s) : Flip w v s :=
  ⟨by have := e.change; tauto,fun t ht => (e.same t ht).symm⟩

theorem Flip.unique (e : Flip v w s) (e' : Flip v w t) : s = t := by
  by_contra hn
  have := e'.same s hn
  have := e.change
  tauto

theorem Flip.unique_end (e : Flip v w s) (e' : Flip v z s) : w = z := by
  ext u
  by_cases hu : u = s
  · subst u
    exact e.symm.change.trans e'.symm.change.symm
  exact (e.same u hu).symm.trans (e'.same u hu)

theorem Flip.smul (e : Flip v w s) (g : G) : Flip (g • v) (g • w) (g*s) where
  change := by simp only [mem_smul,inv_mul_cancel_left, e.change]
  same t ht := by
    rw [mem_smul,mem_smul]
    exact e.same _ (fun he => ht (eq_mul_of_inv_mul_eq he))

theorem Flip.side_change (e : Flip v w s) : side A w.val s = (side A v.val s)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff,mem_side,e.change]
  tauto

theorem Flip.side_same (e : Flip v w s) (ht : t ≠ s) : side A v.val t = side A w.val t := by
  ext x; rw [mem_side,mem_side,e.same _ ht]

theorem Flip.far (e : Flip v w s) : s ∈ v.far ↔ s ∉ w.far := by
  simp only [mem_far,e.side_change,Set.mem_compl_iff,not_not]

def Down (v w : Orientation h) : Prop := ∃ s ∈ v.far, Flip v w s

theorem Down.closer (e : Down v w) : depth w < depth v := by
  obtain ⟨s,hs,he⟩ := e
  have hn := he.far.mp hs
  apply Set.ncard_lt_ncard _ v.finite
  refine ⟨?_,fun h => hn (h hs)⟩
  intro t ht
  have hts : t ≠ s := fun eq => hn (eq ▸ ht)
  change 1 ∉ side A v.val t
  rw [he.side_same hts]
  exact ht

theorem Flip.no_subset (e : Flip v w s) (ht : t ≠ s) :
    ¬ side A v.val t ⊆ side A v.val s := by
  intro hl
  obtain ⟨x,hx,hy⟩ := w.valid t s
  rw [← e.side_same ht] at hx
  rw [e.side_change] at hy
  exact hy (hl hx)

theorem Down.unique (e : Down v w) (e' : Down v z) : w = z := by
  obtain ⟨s,hs,he⟩ := e
  obtain ⟨t,ht,he'⟩ := e'
  rcases eq_or_ne s t with rfl | hn
  · exact he.unique_end he'
  rcases v.comparable hs ht with h₁ | h₂
  · exact False.elim (he'.no_subset hn h₁)
  exact False.elim (he.no_subset hn.symm h₂)

theorem down_exists (hf : NoFiniteSubgroups G) (v : Orientation h) (hv : v ≠ root h) :
    ∃ w, Down v w := by
  classical
  obtain ⟨s,hs,hmin⟩ := Set.Finite.exists_minimalFor (side A v.val) v.far v.finite
    (v.far_nonempty hv)
  let o : Set G := {t | if t = s then t ∉ v.val else t ∈ v.val}
  have change : side A o s = (side A v.val s)ᶜ := by
    ext x; simp [mem_side,o]; tauto
  have same (t : G) (ht : t ≠ s) : side A o t = side A v.val t := by
    ext x; simp [mem_side,o,ht]
  have h1 : 1 ∈ side A o s := by rw [change]; exact hs
  have meet (t : G) : (side A o s ∩ side A o t).Nonempty := by
    by_cases ht : t = s
    · exact ⟨1,h1,ht.symm ▸ h1⟩
    rw [same _ ht]
    by_cases hmem : t ∈ v.far
    · rw [change]
      by_contra hn
      have hle : side A v.val t ⊆ side A v.val s :=
        fun x hx => Classical.byContradiction fun h => hn ⟨x,h,hx⟩
      exact ht (v.side_injective hf (le_antisymm hle (hmin hmem hle)))
    exact ⟨1,h1,Classical.byContradiction hmem⟩
  have fin : {t | 1 ∉ side A o t}.Finite := by
    apply v.finite.subset
    intro t ht
    have hn : t ≠ s := by rintro rfl; exact ht h1
    rwa [Set.mem_ofPred_eq, same _ hn] at ht
  have valid (t r : G) : (side A o t ∩ side A o r).Nonempty := by
    by_cases ht : t = s
    · subst t; exact meet r
    by_cases hr : r = s
    · rw [hr,Set.inter_comm]; exact meet t
    rw [same _ ht,same _ hr]
    exact v.valid t r
  exact ⟨⟨o,fin,valid⟩,s,hs,⟨by simp [o],fun t ht => by simp [o,ht]⟩⟩

def Arrow (v w : Orientation h) : Prop := ∃ s, Flip v w s ∧ s ∈ w.val

theorem Arrow.smul (e : Arrow v w) (g : G) : Arrow (g • v) (g • w) := by
  obtain ⟨s,he,hs⟩ := e
  exact ⟨_,he.smul g,by simpa only [mem_smul,inv_mul_cancel_left] using hs⟩

theorem Arrow.free (e : Arrow v w) (g : G) (hv : g • v = v) (hw : g • w = w) : g = 1 := by
  obtain ⟨s,he,_⟩ := e
  have eg := he.smul g
  rw [hv,hw] at eg
  exact mul_right_cancel ((eg.unique he).trans (one_mul s).symm)

theorem Arrow.asymm (e : Arrow v w) (e' : Arrow w v) : False := by
  obtain ⟨s,he,hs⟩ := e
  obtain ⟨t,ht,hm⟩ := e'
  rw [ht.unique he.symm] at hm
  exact (he.change.mp hm) hs

theorem Arrow.down (e : Arrow v w) : Down v w ∨ Down w v := by
  obtain ⟨s,he,_⟩ := e
  by_cases hs : s ∈ v.far
  · exact Or.inl ⟨s,hs,he⟩
  exact Or.inr ⟨s,not_not.mp (mt he.far.mpr hs),he.symm⟩

theorem Down.directed (e : Down v w) : Arrow v w ∨ Arrow w v := by
  obtain ⟨s,_,he⟩ := e
  by_cases hs : s ∈ w.val
  · exact Or.inl ⟨s,he,hs⟩
  exact Or.inr ⟨s,he.symm,he.change.mpr hs⟩

end Parafree.Cuts.Orientation
