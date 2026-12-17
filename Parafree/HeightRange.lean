module

public import Parafree.HeightFiniteOpen
public import Parafree.FreeKernel
import Lean.Elab.Tactic.Omega

/-!
# Nontrivial kernel elements have conjugates in only finitely many levels
-/

@[expose] public section

namespace Parafree.Height

universe u v

open Fractions

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}
    {χ : G →* Multiplicative ℤ} {b t x y : G}
    {M : Type v} [Group M] {ι : M →* G}

theorem separate (h : CountsPLifts.{u,u} G p r) (hrk : 0 < r)
    (hp : p.Prime) (hr : ResiduallyP G p) {x y : G} (hn : ¬ Commute x y) :
    ∃ (B : Subgroup G) (hx : x ∈ B) (hy : y ∈ B),
      B.FiniteIndex ∧ Lifts B p ∧ (∃ i, pSeries G p i ≤ B) ∧
      Distinguishes p (⟨x,hx⟩ : B) ⟨y,hy⟩ ∧ Distinguishes p (⟨y,hy⟩ : B) ⟨x,hx⟩ := by
  have hne : x*y*(y*x)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.mp e)
  obtain ⟨Q,hQ,hf,hq,f,he⟩ := hr _ hne
  rw [map_mul,map_inv,map_mul,map_mul,ne_eq,mul_inv_eq_one] at he
  let C := Subgroup.closure ({f x,f y} : Set Q)
  have hx : f x ∈ C := Subgroup.subset_closure (by simp)
  have hy : f y ∈ C := Subgroup.subset_closure (by simp)
  let a : C := ⟨_,hx⟩
  let b : C := ⟨_,hy⟩
  have hnc : ¬ Commute a b := fun e => he (congrArg Subtype.val e)
  have hs : Subgroup.closure ({a,b} : Set C) = ⊤ := closure_pair rfl _ _
  obtain ⟨χ,hχ,hχ'⟩ := finite_pair_char hp (hq.to_subgroup C) hnc hs
  obtain ⟨ψ,hψ,hψ'⟩ := finite_pair_char hp (hq.to_subgroup C)
    (x := b) (y := a) (fun e => hnc e.symm) (by rwa [Set.pair_comm])
  let B := C.comap f
  let q : B →* C := (f.comp B.subtype).codRestrict C (fun g => g.property)
  obtain ⟨i,hi⟩ := pSeries_le_ker hp hq f
  exact ⟨B,hx,hy,Subgroup.finiteIndex_of_le (MonoidHom.ker_le_comap f C),
    open_lifts hp hq hrk h f C,
    ⟨i,hi.trans (MonoidHom.ker_le_comap _ _)⟩,⟨χ.comp q,hχ,hχ'⟩,⟨ψ.comp q,hψ,hψ'⟩⟩


theorem no_commute (hc : CyclicCentralizers G)
    (hb : b ≠ 1) (hz : χ b = 1) (ht : χ t ≠ 1) : ¬ Commute b t := by
  intro h
  let C := Subgroup.centralizer ({b} : Set G)
  have hc' : IsCyclic C := hc b hb
  have hb' : b ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl b)
  have ht' : t ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr h.symm
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (ha ⟨b,hb'⟩)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (ha ⟨t,ht'⟩)
  have hi' : a.val ^ i = b := congrArg Subtype.val hi
  have hj' : a.val ^ j = t := congrArg Subtype.val hj
  rw [← hi',map_zpow] at hz
  have he := congrArg Multiplicative.toAdd hz
  rw [toAdd_zpow,zsmul_eq_mul,Int.cast_id,toAdd_one] at he
  rcases mul_eq_zero.mp he with hi|ha'
  · rw [hi,zpow_zero] at hi'
    exact hb hi'.symm
  apply ht
  rw [← hj',map_zpow,show χ a.val = 1 from Multiplicative.toAdd.injective ha',one_zpow]

/-- Finiteness of heights of conjugators from each fixed nontrivial
kernel element into any finitely generated subgroup of the kernel. -/
def Restricted (χ : G →* Multiplicative ℤ) : Prop :=
  ∀ (b : G), b ≠ 1 → χ b = 1 → ∀ (M : Type u) [Group M] [Group.FG M] (ι : M →* G),
    (∀ i, χ (ι i) = 1) → (values χ b ι).Finite

theorem restricted (hp : p.Prime) (hr : ResiduallyP G p)
    (hl : CountsPLifts.{u,u} G p r) (hrk : 0 < r)
    (hc : CyclicCentralizers G) (ht : χ t ≠ 1) : Restricted χ := by
  intro b hb hz M _ _ ι hi
  obtain ⟨C,hb',ht',_,hl',_,h₁,h₂⟩ := separate hl hrk hp hr (no_commute hc hb hz ht)
  exact finite_cosets hp hl' h₁ h₂ hz hi

end Parafree.Height
