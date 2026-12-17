module

public import Parafree.ShiftCompatible
import Lean.Elab.Tactic.Omega

/-!
# Compatibility of finite windows after taking a power
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {X : Type u} [Group X] {f g : G → X} {a : X} {m : ℕ}

theorem sliding_all [IsFreeGroup G] (hr : ResiduallyP G 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α U) Y)
    (hm : Optimum α D₀ Y.card) (hpos : 0 < m)
    (hf : Law (band α U m) f)
    (ha : ∀ x ∈ U, f ((α ^ m) x) = a * f x * a⁻¹) (n : ℕ) :
    ∃ k, Sliding α U f a m n k := by
  induction n with
  | zero =>
    exact ⟨f,by rw [Nat.zero_add];exact hf,fun _ _ => rfl,ha⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    exact hk.lift hpos hy (pow_extends hr hu hd hy hm (n+m))

theorem compatible_power [IsFreeGroup G] (hr : ResiduallyP G 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α U) Y)
    (hm : Optimum α D₀ Y.card) (hpos : 0 < m)
    (hf : Law (band α U m) f)
    (ha : ∀ x ∈ U, f ((α ^ m) x) = a * f x * a⁻¹) (n : ℕ) :
    ∃ k, Compatible (α ^ m) (band α U m) f a n k := by
  obtain ⟨k,hk⟩ := sliding_all hr hu hd hy hm hpos hf ha ((n+1)*m)
  refine ⟨k,hk.law.restrict (multiples α U m (n+1)),hk.base,?_⟩
  intro x hx
  apply hk.shift
  rw [Nat.succ_mul]
  exact multiples _ _ _ _ hx

end Parafree.Coherence
