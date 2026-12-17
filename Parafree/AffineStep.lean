module

public import Parafree.TreeGauge
public import Parafree.VertexRank
import Lean.Elab.Tactic.Omega

/-!
# The relative cut step for finitely generated subgroups
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


open Cuts

theorem on_subgroup {p : ℕ} (h : ResiduallyP G p) (hi : Function.Injective q) :
    ResiduallyP K p := by
  intro k hk
  have hn : q k ≠ 1 := fun e => hk (hi (e.trans q.map_one.symm))
  obtain ⟨Q,hQ,hf,hp,f,hf'⟩ := h _ hn
  exact ⟨Q,hQ,hf,hp,f.comp q,hf'⟩

theorem solves_bot (C : ActionLift π V) :
    C.Solves (⊥ : Subgroup G).subtype (1 : (⊥ : Subgroup G) →* F) := by
  refine ⟨fun k => ?_,fun _ => 1,fun v => map_one π,fun k v => ?_⟩
  · rw [show k = 1 from Subsingleton.elim _ _]
    simp
  rw [show k = 1 from Subsingleton.elim _ _]
  simp [C.one]

theorem root_fixed {A : Set K} (ha : WallSystem A) (hr : World.Relative q H A)
    {k : K} (hk : q k ∈ H) : k • Orientation.root ha = Orientation.root ha := by
  apply Orientation.ext
  ext t
  rw [Orientation.mem_smul]
  change 1 ∈ wall A (k⁻¹*t) ↔ 1 ∈ wall A t
  simp only [mem_wall,mul_inv_rev,inv_inv,mul_one]
  exact (hr t⁻¹ (t⁻¹*k) (by simpa using hk)).symm

theorem tree_cover (W : World G V I Z) (hi : Function.Injective q)
    {A : Set K} (ha : WallSystem A) (hl : W.Local q A) :
    ∀ x ∈ W.core q.range, ∃ v : Orientation ha, ∀ k, q k • x = x → k • v = v := by
  intro x hx
  refine ⟨W.orientation q hi hl ha x hx,fun k hk => ?_⟩
  rw [← W.orientation_smul]
  congr 1

theorem step (W : World G V I Z) (hf : NoFiniteSubgroups G)
    (hi : Function.Injective q) (hπ : Function.Surjective π)
    {ρ : H →* F} {A : Set K} (ha : WallSystem A) (hA : A ∈ W.tests q H)
    (T : RootedTree (Orientation ha)) [MulAction K T.Edge] (hc : T.Compatible K)
    (he : ∀ e : T.Edge, stabilizer K e = ⊥)
    (hw : Extends C (q.comp (stabilizer K (Orientation.root ha)).subtype) ρ)
    (hv : ∀ v : Orientation ha, v ≠ Orientation.root ha →
      ∃ f : stabilizer K v →* F, C.Solves (q.comp (stabilizer K v).subtype) f) :
    Extends C q ρ := by
  let w := Orientation.root ha
  have ex (v : Orientation ha) : ∃ f : stabilizer K v →* F,
      C.Solves (q.comp (stabilizer K v).subtype) f ∧
      (v = w → ∀ (k : stabilizer K v) (hk : q k.val ∈ H), f k = ρ ⟨_,hk⟩) := by
    rcases eq_or_ne v w with rfl | hn
    · obtain ⟨f,hs,hh⟩ := hw
      exact ⟨f,hs,fun _ => hh⟩
    obtain ⟨f,hs⟩ := hv _ hn
    exact ⟨f,hs,fun h => False.elim (hn h)⟩
  choose f hs hb using ex
  obtain ⟨σ,hσ,hb'⟩ := glue_solutions W hf hi hπ T hc he w
    (tree_cover W hi ha hA.1) f hs
  refine ⟨σ,hσ,fun k hk => ?_⟩
  rw [hb' _ (root_fixed ha hA.2.1 hk)]
  exact hb _ rfl _ hk

end Parafree.Almost
