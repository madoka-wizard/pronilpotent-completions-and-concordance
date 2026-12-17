module

public import Parafree.ProTree
public import Parafree.AffineLimit
import Lean.Elab.Tactic.Omega

/-!
# A constant lift with compatible changes of origin on all vertex stabilizers
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Almost MulAction

variable {K : Type u} [Group K] {V : Type v} [MulAction K V]
  {F : Type b} [Group F] {π : F →* K}
  {I : Type w} [MulAction K I] {Z : Type z}

/-- Triviality of the fixed subgroups in the kernel of the extension.
This gives uniqueness of a gauge as soon as the vertex has nontrivial stabilizer. -/
def RigidKernel (π : F →* K) : Prop :=
  ∀ c a b : F, π c ≠ 1 → π a = 1 → π b = 1 →
    a*c*a⁻¹ = b*c*b⁻¹ → a = b

theorem gauge_limit [Finite Z] [Countable K] (W : World K V I Z)
    (C : ActionLift π V) (hf : NoFiniteSubgroups K) (hr : ResiduallyP K 2)
    (hπ : Function.Surjective π) (hu : RigidKernel π) :
    ∃ σ : K →* F, C.Solves (MonoidHom.id K) σ := by
  obtain ⟨S,hs,h⟩ := Almost.Stage.exhaust W C hf hr hπ
  choose idx hi using h
  let f (g : K) := (S (idx g)).lift ⟨g,hi g⟩
  have he (g : K) (n : ℕ) (hn : g ∈ (S n).group) : f g = (S n).lift ⟨g,hn⟩ := by
    rcases le_total n (idx g) with hle | hle
    · exact (hs _ _ hle).2 g hn (hi g)
    exact ((hs _ _ hle).2 g (hi g) hn).symm
  have hm (g k : K) : f (g*k) = f g * f k := by
    let n := max (idx g) (idx k)
    have hg : g ∈ (S n).group := (hs _ _ (le_max_left _ _)).1 (hi g)
    have hk : k ∈ (S n).group := (hs _ _ (le_max_right _ _)).1 (hi k)
    rw [he _ n ((S n).group.mul_mem hg hk),he _ n hg,he _ n hk]
    exact map_mul (S n).lift ⟨_,hg⟩ ⟨_,hk⟩
  let σ := MonoidHom.mk' f hm
  have hσ (g : K) : π (σ g) = g := (S (idx g)).solves.proj ⟨_,hi g⟩
  choose A ha hc using fun n => (S n).solves.gauge
  have hC (v : V) (g : K) (hg : g • v = v) (n : ℕ) (hn : g ∈ (S n).group) :
      A n v * C.val g v = σ g * A n v := by
    have hh : A n (g • v) * C.val g v = (S n).lift ⟨g,hn⟩ * A n v := hc n ⟨g,hn⟩ v
    rw [hg,← he _ n hn] at hh
    exact hh
  refine ⟨σ,C.solves_of_stabilizers σ hσ ?_⟩
  intro v
  by_cases hn : ∃ g : K, g ≠ 1 ∧ g • v = v
  · obtain ⟨g,hg,hgv⟩ := hn
    refine ⟨A (idx g) v,ha _ _,?_⟩
    intro k hk
    let n := max (idx g) (idx k)
    have hg' : g ∈ (S n).group := (hs _ _ (le_max_left _ _)).1 (hi g)
    have hk' : k ∈ (S n).group := (hs _ _ (le_max_right _ _)).1 (hi k)
    have eq : A (idx g) v = A n v := by
      apply hu (C.val g v) _ _ (by rw [C.proj];exact hg) (ha _ _) (ha _ _)
      rw [hC v g hgv _ (hi g),hC v g hgv n hg',mul_inv_cancel_right,mul_inv_cancel_right]
    rw [eq]
    exact hC v k hk n hk'
  refine ⟨1,map_one _,fun g hg => ?_⟩
  have h1 : g = 1 := Classical.byContradiction fun h => hn ⟨_,h,hg⟩
  simp [h1]

end Parafree.Pro
