module

public import Parafree.BandEscape
import Lean.Elab.Tactic.Omega

/-!
# The relative generators of each individual translate
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {f g : G → D} {a d : D} {m : ℕ}

theorem pow_generates (hy : Generates U (step α U) Y) (n : ℕ) :
    Generates (band α U n) (band α U (n+1)) ((α ^ n) '' (Y : Set G)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa [band] using hy
  | succ n ih =>
    rw [pow_succ']
    change Generates _ _ ((α ∘ (α ^ n)) '' _)
    rw [Set.image_comp]
    exact shifted_generates ih

theorem pow_extends [IsFreeGroup G] (hr : ResiduallyP G 2) (hu : U.FG) (hd : D₀ ≤ U)
    (hy : Generates U (step α U) Y) (hm : Optimum α D₀ Y.card) (n : ℕ) :
    Extends (band α U n) (band α U (n+1)) ((α ^ n) '' (Y : Set G)) := by
  classical
  let B := Y.image (α ^ n)
  have hc : B.card = Y.card := Finset.card_image_of_injective Y (α ^ n).injective
  have he : (B : Set G) = (α ^ n) '' (Y : Set G) := Finset.coe_image
  have hB : Generates (band α U n) (band α U (n+1)) B := by rw [he];exact pow_generates hy n
  rw [← he]
  exact Diagram.relative_freeness hr (band_fg hu α n) (hd.trans band_initial)
    hB (hc.symm ▸ hm)

theorem pow_band {n : ℕ} (hx : x ∈ band α U n) (m : ℕ) :
    (α ^ m) x ∈ band α U (n+m) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [pow_succ',MulAut.mul_apply,← Nat.add_assoc]
    exact step_in α ih

theorem multiples (α : G ≃* G) (U : Subgroup G) (m n : ℕ) :
    band (α ^ m) (band α U m) n ≤ band α U (n*m + m) := by
  induction n with
  | zero => rw [Nat.zero_mul,Nat.zero_add];exact le_rfl
  | succ n ih =>
    rw [Nat.succ_mul,band]
    exact step_le (ih.trans (band_mono _ _ (by omega))) (fun _ hx => pow_band (ih hx) m)

end Parafree.Coherence
