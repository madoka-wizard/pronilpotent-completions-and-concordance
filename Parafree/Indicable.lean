module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

/-!
# Unique products from characters on subgroups
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G]


def Indicable (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ →
    ∃ f : G → ℤ, (∀ a ∈ H, ∀ b ∈ H, f (a*b) = f a + f b) ∧ ∃ x ∈ H, f x ≠ 0

private theorem varying (hi : Indicable G) (A B : Finset G)
    (a : G) (_ha : a ∈ A) (b : G) (_hb : b ∈ B) (hn : 1 < A.card ∨ 1 < B.card) :
    ∃ f g : G → ℤ,
      (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ A, ∀ t ∈ B, x*y = z*t → f x + g y = f z + g t) ∧
      ((∃ x ∈ A, f x ≠ f a) ∨ ∃ y ∈ B, g y ≠ g b) := by
  let S : Set G := (fun x => a⁻¹*x) '' (A : Set G) ∪ (fun y => y*b⁻¹) '' (B : Set G)
  let H := Subgroup.closure S
  have hx (x : G) (h : x ∈ A) : a⁻¹*x ∈ H :=
    Subgroup.subset_closure (Set.mem_union_left _ ⟨x,h,rfl⟩)
  have hy (y : G) (h : y ∈ B) : y*b⁻¹ ∈ H :=
    Subgroup.subset_closure (Set.mem_union_right _ ⟨y,h,rfl⟩)
  have hH : H ≠ ⊥ := by
    intro he
    have hu (x : G) (h : x ∈ A) : x = a := by
      have hh := hx x h
      rw [he,Subgroup.mem_bot,inv_mul_eq_one] at hh
      exact hh.symm
    have hv (y : G) (h : y ∈ B) : y = b := by
      have hh := hy y h
      rw [he,Subgroup.mem_bot,mul_inv_eq_one] at hh
      exact hh
    rcases hn with h | h
    · exact (not_le_of_gt h) (Finset.card_le_one_iff.mpr fun {x y} h₁ h₂ =>
        (hu x h₁).trans (hu y h₂).symm)
    exact (not_le_of_gt h) (Finset.card_le_one_iff.mpr fun {x y} h₁ h₂ =>
      (hv x h₁).trans (hv y h₂).symm)
  obtain ⟨f,hm,t,ht,hnt⟩ := hi H hH
  have ho : f 1 = 0 := by
    have e := hm 1 H.one_mem 1 H.one_mem
    rw [one_mul] at e
    omega
  refine ⟨fun x => f (a⁻¹*x),fun y => f (y*b⁻¹),?_,?_⟩
  · intro x h₁ y h₂ z h₃ w h₄ he
    rw [← hm _ (hx _ h₁) _ (hy _ h₂),← hm _ (hx _ h₃) _ (hy _ h₄)]
    rw [mul_assoc,← mul_assoc x,he,mul_assoc z,mul_assoc]
  by_contra hv
  apply hnt
  have hz : ∀ s ∈ H, f s = 0 := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨x,h,rfl⟩ | ⟨y,h,rfl⟩
      · exact (not_not.mp (fun hne => hv (.inl ⟨x,h,hne⟩))).trans (by simp [ho])
      exact (not_not.mp (fun hne => hv (.inr ⟨y,h,hne⟩))).trans (by simp [ho])
    | one => exact ho
    | mul x y h₁ h₂ ih₁ ih₂ => rw [hm x h₁ y h₂,ih₁,ih₂,add_zero]
    | inv x h ih =>
      have e := hm _ h _ (H.inv_mem h)
      rwa [mul_inv_cancel,ho,ih,zero_add,eq_comm] at e
  exact hz t ht

private theorem uniqueAux (hi : Indicable G) (n : ℕ) {A B : Finset G}
    (hu : A.card + B.card = n) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, UniqueMul A B x y := by
  classical
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hn : 1 < A.card ∨ 1 < B.card
    · obtain ⟨a,ha'⟩ := ha
      obtain ⟨b,hb'⟩ := hb
      obtain ⟨f,g,he,hv⟩ := varying hi A B a ha' b hb' hn
      obtain ⟨x,hx,hfx⟩ := Finset.exists_max_image A f ⟨a,ha'⟩
      obtain ⟨y,hy,hgy⟩ := Finset.exists_max_image B g ⟨b,hb'⟩
      let S := A.filter (fun z => f z = f x)
      let T := B.filter (fun w => g w = g y)
      have hs : S ⊆ A := Finset.filter_subset _ _
      have ht : T ⊆ B := Finset.filter_subset _ _
      have hlt : S.card + T.card < n := by
        have h₁ := Finset.card_le_card hs
        have h₂ := Finset.card_le_card ht
        by_contra! h
        have hS := Finset.eq_of_subset_of_card_le hs (by omega)
        have hT := Finset.eq_of_subset_of_card_le ht (by omega)
        have h₃ (z) (hz : z ∈ A) : f z = f x :=
          (Finset.mem_filter.mp (show z ∈ S from hS.symm ▸ hz)).2
        have h₄ (w) (hw : w ∈ B) : g w = g y :=
          (Finset.mem_filter.mp (show w ∈ T from hT.symm ▸ hw)).2
        rcases hv with ⟨z,hz,hne⟩ | ⟨w,hw,hne⟩
        · exact hne ((h₃ z hz).trans (h₃ a ha').symm)
        exact hne ((h₄ w hw).trans (h₄ b hb').symm)
      obtain ⟨z,hz,w,hw,hzw⟩ := ih _ hlt (A := S) (B := T) rfl
        ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩ ⟨y,Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
      refine ⟨z,hs hz,w,ht hw,?_⟩
      intro c d hc hd e
      have e' := he c hc d hd z (hs hz) w (ht hw) e
      rw [(Finset.mem_filter.mp hz).2,(Finset.mem_filter.mp hw).2] at e'
      have h₁ := hfx c hc
      have h₂ := hgy d hd
      exact hzw (Finset.mem_filter.mpr ⟨hc,by omega⟩)
        (Finset.mem_filter.mpr ⟨hd,by omega⟩) e
    exact UniqueMul.of_card_le_one ha hb (by omega) (by omega)

theorem Indicable.uniqueProds (hi : Indicable G) : UniqueProds G :=
  ⟨fun ha hb => uniqueAux hi _ rfl ha hb⟩

end Parafree.Fractions
