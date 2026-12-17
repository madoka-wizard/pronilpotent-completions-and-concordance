module

public import Parafree.ShiftedBand
import Lean.Elab.Tactic.Omega

/-!
# Inducting the power conjugacy relation one translate at a time
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {X : Type u} [Group X] {f g : G → X} {a : X} {m : ℕ}

structure Sliding (α : G ≃* G) (U : Subgroup G) (f : G → X) (a : X)
    (m n : ℕ) (g : G → X) : Prop where
  law : Law (band α U (n+m)) g
  base : ∀ x ∈ band α U m, g x = f x
  shift : ∀ x ∈ band α U n, g ((α ^ m) x) = a * g x * a⁻¹

theorem Sliding.lift (hm : 0 < m) (hk : Sliding α U f a m n g)
    (hy : Generates U (step α U) Y)
    (he : Extends (band α U (n+m)) (band α U (n+m+1))
      ((α ^ (n+m)) '' (Y : Set G))) :
    ∃ k, Sliding α U f a m (n+1) k := by
  let β := α ^ m
  let z (x : G) := a * g (β.symm x) * a⁻¹
  obtain ⟨k,hl,hk',hz⟩ := he X g z hk.law
  have heq : n+1+m = n+m+1 := by omega
  have hL : Law (band α U (n+1+m)) k := heq.symm ▸ hl
  refine ⟨k,hL,fun t ht => (hk' _ (band_mono _ _ (by omega) ht)).trans (hk.base _ ht),?_⟩
  have h₁ : Law (band α U (n+1)) (fun x => k (β x)) := by
    intro x hx y hy'
    dsimp only
    rw [map_mul,hL _ (pow_band hx m) _ (pow_band hy' m)]
  apply (pow_generates hy n).eq_law h₁
    (conjugate_law (hL.restrict (band_mono _ _ (by omega))) a)
  · intro x hx
    rw [hk' _ (pow_band hx m),hk' _ (band_mono _ _ (by omega) hx),hk.shift _ hx]
  rintro _ ⟨y,h,rfl⟩
  have ht : β ((α ^ n) y) ∈ (α ^ (n+m)) '' (Y : Set G) := by
    refine ⟨y,h,?_⟩
    rw [Nat.add_comm n m,pow_add];rfl
  rw [hz _ ht]
  unfold z
  rw [β.symm_apply_apply]
  have hmem : (α ^ n) y ∈ band α U (n+m) := by
    have hc : (α ^ n) y ∈ band α U (n+1) := (pow_generates hy n).mem ⟨y,h,rfl⟩
    exact band_mono _ _ (by omega) hc
  rw [hk' _ hmem]

end Parafree.Coherence
