module

public import Parafree.OntoWeight
public import Parafree.FiniteClasses
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous approximation for the two opposite orders
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {m : ℕ} {a b g t : G} {s : Bool}

namespace Weight

variable (W : Weight T m)

def signed (s : Bool) : Weight T m where
  val g := if s then -W.val g else W.val g
  mul a ha b hb := by cases s <;> simp [W.mul _ ha _ hb,add_comm]
  ker g hg := by simp [W.ker _ hg]

theorem few_bound {S : Set G} (h : Few (T.N m) S) :
    ∃ c : ℤ, ∀ g ∈ S, g ∈ T.H m → c ≤ W.val g := by
  obtain ⟨F,_,_,hcov⟩ := h.reps
  obtain ⟨c,hc⟩ := (F.image fun t => -W.val t).exists_le
  refine ⟨-c,fun g hg hmem => ?_⟩
  obtain ⟨t,ht,he⟩ := hcov g hg
  have ht' := (T.H m).inv_mem_iff.mp (((T.H m).mul_mem_cancel_left hmem).mp (T.le _ he))
  rw [W.same hmem ht' he]
  exact neg_le.mp (hc _ (Finset.mem_image_of_mem _ ht))

theorem both (T : Tower G) (hn : ∃ g, g ∉ T.N m) (F : Finset G)
    (hF : (F : Set G) ⊆ T.H m) :
    ∃ W : Weight T m, W.Onto ∧ ∀ s a, a ∈ F → ∀ b ∈ F,
      T.Up s m (a*b⁻¹) → (W.signed s).val b < (W.signed s).val a := by
  classical
  let D := (F ×ˢ F).image fun t => t.1*t.2⁻¹
  let S := D.filter (T.Up false m)
  have hs : ∀ a ∈ S, a ∈ T.H m ∧ T.Up false m a := by
    intro a ha
    obtain ⟨h,hh⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact ⟨(T.H m).mul_mem (hF hx) ((T.H m).inv_mem (hF hy)),hh⟩
  obtain ⟨W,ho,hW⟩ := choose_onto T hn S hs
  have upper (a : G) (ha : a ∈ F) (b : G) (hb : b ∈ F)
      (hu : T.Up false m (a*b⁻¹)) : W.val b < W.val a := by
    apply sub_pos.mp
    rw [← W.diff (hF ha) (hF hb)]
    exact hW _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,hu⟩)
  refine ⟨W,ho,fun s a ha b hb hu => ?_⟩
  cases s with
  | false => exact upper a ha b hb hu
  | true =>
    have hh := hu.flip
    rw [mul_inv_rev,inv_inv] at hh
    exact neg_lt_neg (upper b hb a ha hh)

theorem bound (F : Finset G) :
    ∃ B : ℤ, ∀ t ∈ F, ∀ s, -B ≤ (W.signed s).val t := by
  obtain ⟨B,hB⟩ := (F.image fun t => max (W.val t) (-W.val t)).exists_le
  refine ⟨B,fun t ht s => ?_⟩
  have he := hB _ (Finset.mem_image_of_mem _ ht)
  cases s <;> simp only [signed,Bool.false_eq_true,↓reduceIte] <;> omega

end Weight

end Parafree.Fractions
