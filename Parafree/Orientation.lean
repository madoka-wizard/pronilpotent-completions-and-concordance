module

public import Parafree.Walls
import Lean.Elab.Tactic.Omega

/-!
# Consistent choices of sides in a nested family
-/

@[expose] public section

namespace Parafree.Cuts

universe u

variable {G : Type u} [Group G] {A : Set G}

def side (A o : Set G) (s : G) : Set G := {x | x ∈ wall A s ↔ s ∈ o}

theorem mem_side {o : Set G} {s x : G} : x ∈ side A o s ↔ (x ∈ wall A s ↔ s ∈ o) := Iff.rfl

theorem side_pos {o : Set G} {s : G} (hs : s ∈ o) : side A o s = wall A s := by
  ext; simp [mem_side,hs]

theorem side_neg {o : Set G} {s : G} (hs : s ∉ o) : side A o s = (wall A s)ᶜ := by
  ext; simp [mem_side,hs]

/-- Orientations differing from the principal one at 1 in finitely many places. -/
@[ext] structure Orientation (_h : WallSystem A) where
  val : Set G
  finite : {t | 1 ∉ side A val t}.Finite
  valid : ∀ s t, (side A val s ∩ side A val t).Nonempty

namespace Orientation

variable {h : WallSystem A}

def root (h : WallSystem A) : Orientation h where
  val := {t | 1 ∈ wall A t}
  finite := by simp [side]
  valid s t := ⟨1,Iff.rfl,Iff.rfl⟩

def far (v : Orientation h) : Set G := {t | 1 ∉ side A v.val t}

noncomputable def depth (v : Orientation h) := v.far.ncard

theorem mem_far {v : Orientation h} {t : G} :
    t ∈ v.far ↔ 1 ∉ side A v.val t := Iff.rfl

theorem far_nonempty (v : Orientation h) (hv : v ≠ root h) : v.far.Nonempty := by
  by_contra hn
  apply hv
  apply Orientation.ext
  ext t
  change t ∈ v.val ↔ 1 ∈ wall A t
  exact ((show 1 ∈ side A v.val t from
    Classical.byContradiction fun ht => hn ⟨t,ht⟩) : 1 ∈ wall A t ↔ t ∈ v.val).symm

theorem mem_move (g t x : G) (o : Set G) :
    x ∈ side A (wall o g) t ↔ g⁻¹*x ∈ side A o (g⁻¹*t) := by
  simp [mem_side,mem_wall]

def move (g : G) (v : Orientation h) : Orientation h where
  val := wall v.val g
  finite := by
    apply ((v.finite.image (fun t => g*t)).union (h.finite_separation 1 g)).subset
    intro t ht
    change 1 ∉ side A (wall v.val g) t at ht
    by_cases he : 1 ∈ wall A t ↔ g ∈ wall A t
    · left
      refine ⟨g⁻¹*t,?_,mul_inv_cancel_left _ _⟩
      intro hm
      apply ht
      have hh := (mem_move (A := A) g t g v.val).mpr (by simpa using hm)
      exact he.trans hh
    exact Or.inr he
  valid s t := by
    obtain ⟨x,hx,hy⟩ := v.valid (g⁻¹*s) (g⁻¹*t)
    exact ⟨g*x,(mem_move ..).mpr (by simpa using hx),(mem_move ..).mpr (by simpa using hy)⟩

instance : MulAction G (Orientation h) where
  smul := move
  one_smul _ := Orientation.ext (wall_one _)
  mul_smul g k v := Orientation.ext (wall_mul v.val g k)

theorem mem_smul {v : Orientation h} {t g : G} :
    t ∈ (g • v).val ↔ g⁻¹*t ∈ v.val := Iff.rfl

theorem no_fixed (v : Orientation h) : ¬ ∀ g : G, g • v = v := by
  intro hv
  have hc (t : G) : t ∈ v.val ↔ 1 ∈ v.val := by
    nth_rw 1 [← hv t]
    rw [mem_smul,inv_mul_cancel]
  classical
  have hs : (fun t : G => t⁻¹) '' v.far = if 1 ∈ v.val then Aᶜ else A := by
    classical
    ext x
    by_cases h : 1 ∈ v.val <;> simp [mem_far,mem_side,mem_wall,hc x⁻¹,h]
  have hf := v.finite.image (fun t : G => t⁻¹)
  change ((fun t : G => t⁻¹) '' v.far).Finite at hf
  rw [hs] at hf
  split at hf
  · exact h.neg hf
  exact h.pos hf

theorem comparable (v : Orientation h) {s t : G} (hs : s ∈ v.far) (ht : t ∈ v.far) :
    side A v.val s ⊆ side A v.val t ∨ side A v.val t ⊆ side A v.val s := by
  have hn : Nested (side A v.val s) (side A v.val t) := by
    by_cases a : s ∈ v.val <;> by_cases b : t ∈ v.val
    · rw [side_pos a,side_pos b]; exact h.nested _ _
    · rw [side_pos a,side_neg b]; exact (h.nested _ _).compl_right
    · rw [side_neg a,side_pos b]; exact (h.nested _ _).compl_left
    · rw [side_neg a,side_neg b]; exact (h.nested _ _).compl_left.compl_right
  rcases hn with hem | hem | hem | hem
  · exact False.elim (hem (v.valid s t))
  · left; exact fun _ ha => Classical.byContradiction fun hb => hem ⟨_,ha,hb⟩
  · right; exact fun _ hb => Classical.byContradiction fun ha => hem ⟨_,ha,hb⟩
  exact False.elim (hem ⟨1,hs,ht⟩)

theorem side_injective (v : Orientation h) (hf : NoFiniteSubgroups G) :
    Function.Injective (side A v.val) := by
  intro s t he
  apply h.distinct hf
  by_cases a : s ∈ v.val <;> by_cases b : t ∈ v.val
  · rw [side_pos a,side_pos b] at he; exact Or.inl he
  · rw [side_pos a,side_neg b] at he; exact Or.inr he
  · rw [side_neg a,side_pos b] at he
    exact Or.inr (by rw [← he,compl_compl])
  · rw [side_neg a,side_neg b] at he
    exact Or.inl (compl_injective he)

end Orientation

end Parafree.Cuts
