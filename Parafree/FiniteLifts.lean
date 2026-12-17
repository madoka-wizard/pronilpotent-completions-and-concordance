module

public import Parafree.NilpotentTargets
public import Mathlib.Algebra.Group.PUnit

/-!
# Lifts to finite p-groups

The cardinality is computed for each prescribed homomorphism, not just for
the homomorphism to a trivial group. This allows iteration through towers.
-/

@[expose] public section

namespace Parafree

universe u v w

variable {G : Type u} [Group G] {D : Type v} [Group D] {B : Type w} [Group B]
  {p r : ℕ}

/-- The fibre over a prescribed homomorphism. -/
abbrev HomLifts (π : D →* B) (f : G →* B) :=
  { F : G →* D // π.comp F = f }

/-- Count the lifts to a finite p-group of every map to a finite p-group.
The target universe is independent of the source. -/
def CountsPLifts (G : Type u) [Group G] (p r : ℕ) : Prop :=
  ∀ (D B : Type v) [Group D] [Group B] [Finite D] [Finite B],
    IsPGroup p D → IsPGroup p B →
    ∀ (π : D →* B), Function.Surjective π → ∀ f : G →* B,
      Nat.card (HomLifts π f) = Nat.card π.ker ^ r

theorem UniversalTuple.card_lifts {x : Fin r → G}
    (hD : UniversalTuple x D) (hB : UniversalTuple x B)
    (π : D →* B) (hπ : Function.Surjective π) (f : G →* B) :
    Nat.card (HomLifts π f) = Nat.card π.ker ^ r := by
  choose t ht using fun i => hπ (f (x i))
  let v : HomLifts π f → (Fin r → π.ker) := fun F i =>
    ⟨F.val (x i) * (t i)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ht]
      exact mul_inv_eq_one.mpr (DFunLike.congr_fun F.property _)⟩
  have hv : Function.Bijective v := by
    constructor
    · intro F F' h
      apply Subtype.ext
      apply hD.1
      funext i
      exact mul_right_cancel (show F.val (x i) * (t i)⁻¹ = F'.val (x i) * (t i)⁻¹
        from congrArg Subtype.val (congrFun h i))
    · intro a
      obtain ⟨F, hF⟩ := hD.2 (fun i => (a i).val * t i)
      change (fun i => F (x i)) = _ at hF
      have hF' (i : Fin r) : F (x i) = (a i).val * t i := congrFun hF i
      have hf : π.comp F = f := by
        apply hB.1
        funext i
        change π (F (x i)) = f (x i)
        rw [hF', map_mul, ht, MonoidHom.mem_ker.mp (a i).property, one_mul]
      refine ⟨⟨F, hf⟩, ?_⟩
      funext i
      apply Subtype.ext
      change F (x i) * (t i)⁻¹ = (a i).val
      rw [hF', mul_inv_cancel_right]
  rw [Nat.card_congr (Equiv.ofBijective v hv), Nat.card_fun, Nat.card_fin]

theorem IsParafree.countsPLifts (h : IsParafree G r) (hp : p.Prime) :
    CountsPLifts.{u,v} G p r := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro D B _ _ _ _ hD hB π hπ f
  obtain ⟨a, ha⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hD.isNilpotent
  obtain ⟨b, hb⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hB.isNilpotent
  obtain ⟨x, hx⟩ := IsParafree.exists_universalTuple.{u,v} h (max a b)
  have h₁ : UniversalTuple x D := hx D (le_bot_iff.mp
    ((Subgroup.lowerCentralSeries_antitone ⊤ (le_max_left a b)).trans ha.le))
  have h₂ : UniversalTuple x B := hx B (le_bot_iff.mp
    ((Subgroup.lowerCentralSeries_antitone ⊤ (le_max_right a b)).trans hb.le))
  exact h₁.card_lifts h₂ π hπ f

theorem CountsPLifts.exists_lift (h : CountsPLifts.{u,v} G p r)
    {D B : Type v} [Group D] [Group B] [Finite D] [Finite B]
    (hD : IsPGroup p D) (hB : IsPGroup p B) (π : D →* B)
    (hπ : Function.Surjective π) (f : G →* B) : ∃ F : G →* D, π.comp F = f := by
  have hc : Nat.card (HomLifts π f) ≠ 0 := by
    rw [h D B hD hB π hπ f]
    exact pow_ne_zero r (Nat.ne_of_gt Nat.card_pos)
  obtain ⟨F, hF⟩ := (Nat.card_ne_zero.mp hc).1
  exact ⟨F, hF⟩

theorem CountsPLifts.card_hom (h : CountsPLifts.{u,v} G p r)
    (D : Type v) [Group D] [Finite D] (hD : IsPGroup p D) :
    Nat.card (G →* D) = Nat.card D ^ r := by
  let π : D →* PUnit.{v+1} := 1
  have hπ : Function.Surjective π := fun y => ⟨1, Subsingleton.elim _ _⟩
  have hB : IsPGroup p PUnit.{v+1} := fun _ => ⟨0, Subsingleton.elim _ _⟩
  let e : HomLifts π (1 : G →* PUnit.{v+1}) ≃ (G →* D) :=
    Equiv.subtypeUnivEquiv (fun _ => MonoidHom.ext fun _ => Subsingleton.elim _ _)
  rw [← Nat.card_congr e, h D _ hD hB π hπ, show π.ker = ⊤ from by simp [π],
    Nat.card_congr (Subgroup.topEquiv (G := D)).toEquiv]

end Parafree
