module

public import Parafree.RootedTree
public import Parafree.VertexCocycle
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Splitting a group acting on a tree with trivial edge stabilizers

Given any surjection π : F → K, lift all vertex stabilizers and integrate
equivariant edge labels along paths in the rooted tree. The result is a
homomorphic section of π. Taking F to be free and using Nielsen–Schreier
gives the particular consequence of Bass–Serre theory needed here.
-/

@[expose] public section

namespace Parafree

open MulAction

universe u v w z

variable {K : Type u} [Group K] {F : Type w} [Group F]
  {V : Type v} [MulAction K V] {π : F →* K}

namespace VertexCocycle

variable (c : VertexCocycle π V)

/-- Lift the transporter for an endpoint of an edge. -/
theorem lift_endpoint {E : Type z} [MulAction K E] (s : OrbitSection K E)
    (hπ : Function.Surjective π) (he : ∀ e : E, stabilizer K e = ⊥)
    (f : E → V) (hf : ∀ k : K, ∀ e : E, f (k • e) = k • f e) :
    ∃ a : E → F, (∀ e, π (a e) = (c.move (f e))⁻¹ * s.move e) ∧
      ∀ k : K, ∀ e : E, a (k • e) = c.val k (f e) * a e := by
  choose t ht using fun e => hπ ((c.move (f e))⁻¹)
  have heq (e : E) : s.move e • f (s.base e) = f e := by
    rw [← hf, s.move_base]
  refine ⟨fun e => c.val (s.move e) (f (s.base e)) * t (s.base e), ?_, ?_⟩
  · intro e
    rw [map_mul, c.project, heq, ht, mul_inv_cancel_right]
  · intro k e
    dsimp only
    rw [s.base_smul, s.move_smul_of_free he, c.mul, heq, mul_assoc]

theorem edge_labels (T : RootedTree V) [MulAction K T.Edge] (hc : T.Compatible K)
    (hπ : Function.Surjective π) (he : ∀ e : T.Edge, stabilizer K e = ⊥) :
    ∃ L : T.Edge → F, (∀ e, π (L e) = (c.move (T.src e))⁻¹ * c.move (T.dst e)) ∧
      ∀ k : K, ∀ e : T.Edge,
        L (k • e) = c.val k (T.src e) * L e * (c.val k (T.dst e))⁻¹ := by
  let s := OrbitSection.choose K T.Edge
  obtain ⟨a, ha, ha'⟩ := c.lift_endpoint s hπ he T.src hc.src_smul
  obtain ⟨b, hb, hb'⟩ := c.lift_endpoint s hπ he T.dst hc.dst_smul
  refine ⟨fun e => a e * (b e)⁻¹, ?_, ?_⟩
  · intro e
    rw [map_mul, map_inv, ha, hb, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right]
  · intro k e
    dsimp only
    rw [ha', hb', mul_inv_rev]
    simp only [mul_assoc]

theorem integrate (T : RootedTree V) [MulAction K T.Edge] (hc : T.Compatible K)
    (hπ : Function.Surjective π) (he : ∀ e : T.Edge, stabilizer K e = ⊥) :
    ∃ P : V → F, (∀ v, π (P v) = c.move v) ∧
      ∀ k : K, ∀ v : V, P (k • v) * c.val k v * (P v)⁻¹ =
        P (k • T.root) * c.val k T.root * (P T.root)⁻¹ := by
  obtain ⟨L, hL, hL'⟩ := c.edge_labels T hc hπ he
  obtain ⟨a, ha⟩ := hπ (c.move T.root)
  let P := T.potential a L
  have hedge (e : T.Edge) : P (T.dst e) = P (T.src e) * L e := T.potential_edge a L e
  refine ⟨P, ?_, ?_⟩
  · intro v
    refine T.connected (fun x => π (P x) = c.move x) ?_ ?_ v
    · exact (congrArg π (T.potential_root a L)).trans ha
    · intro e
      rw [hedge, map_mul, hL, ← mul_assoc, mul_eq_right, mul_inv_eq_one]
  · intro k v
    refine T.constant_of_edges (fun x => P (k • x) * c.val k x * (P x)⁻¹) ?_ v
    intro e
    rw [← hc.dst_smul, hedge (k • e), hc.src_smul, hL', hedge e, mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

include c in
theorem split (T : RootedTree V) [MulAction K T.Edge] (hc : T.Compatible K)
    (hπ : Function.Surjective π) (he : ∀ e : T.Edge, stabilizer K e = ⊥) :
    ∃ ρ : K →* F, ∀ k, π (ρ k) = k := by
  obtain ⟨P, hP, hP'⟩ := c.integrate T hc hπ he
  let ρ (k : K) := P (k • T.root) * c.val k T.root * (P T.root)⁻¹
  have hm (k l : K) : ρ (k * l) = ρ k * ρ l := by
    change P ((k * l) • T.root) * c.val (k * l) T.root * (P T.root)⁻¹ =
      (P (k • T.root) * c.val k T.root * (P T.root)⁻¹) *
        (P (l • T.root) * c.val l T.root * (P T.root)⁻¹)
    rw [← hP' k (l • T.root), mul_smul, c.mul]
    simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨MonoidHom.mk' ρ hm, fun k => ?_⟩
  change π (P (k • T.root) * c.val k T.root * (P T.root)⁻¹) = k
  rw [map_mul, map_mul, map_inv, c.project, hP, hP]
  simp [mul_assoc]

end VertexCocycle

theorem RootedTree.split_epimorphism (T : RootedTree V) [MulAction K T.Edge]
    (hc : T.Compatible K) (hπ : Function.Surjective π)
    (hv : ∀ v : V, IsFreeGroup (stabilizer K v))
    (he : ∀ e : T.Edge, stabilizer K e = ⊥) :
    ∃ ρ : K →* F, ∀ k, π (ρ k) = k := by
  obtain ⟨c⟩ := vertexCocycle_nonempty hπ hv
  exact c.split T hc hπ he

theorem RootedTree.isFreeGroup (T : RootedTree V) [MulAction K T.Edge]
    (hc : T.Compatible K) (hv : ∀ v : V, IsFreeGroup (stabilizer K v))
    (he : ∀ e : T.Edge, stabilizer K e = ⊥) :
    IsFreeGroup K := by
  let π := FreeGroup.lift (fun k : K => k)
  have hπ : Function.Surjective π := fun k => ⟨FreeGroup.of k, FreeGroup.lift_apply_of⟩
  obtain ⟨ρ, hρ⟩ := T.split_epimorphism hc hπ hv he
  have hi : Function.Injective ρ := Function.LeftInverse.injective (g := π) hρ
  let e : K ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  exact IsFreeGroup.ofMulEquiv e.symm

end Parafree
