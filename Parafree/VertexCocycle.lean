module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Lifting vertex stabilizers

Given an epimorphism F → K and an action of K with free stabilizers,
lift the stabilizer cocycle to F. Choosing representatives separately
for the different orbits does not impose any transitivity assumption.
-/

@[expose] public section

namespace Parafree

open MulAction

universe u v w

variable {K : Type u} [Group K] {F : Type w} [Group F]
  {V : Type v} [MulAction K V]

structure OrbitSection (K : Type u) [Group K] (V : Type v) [MulAction K V] where
  base : V → V
  move : V → K
  base_smul : ∀ (k : K) (v : V), base (k • v) = base v
  move_base : ∀ v, move v • base v = v

namespace OrbitSection

noncomputable def choose (K : Type u) [Group K] (V : Type v) [MulAction K V] :
    OrbitSection K V := by
  let b := fun v : V => (Quotient.mk (orbitRel K V) v).out
  have hb (v : V) : ∃ k : K, k • b v = v := by
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel K V) v)).symm
  choose t ht using hb
  refine ⟨b, t, ?_, ht⟩
  intro k v
  exact congrArg Quotient.out
    (show Quotient.mk (orbitRel K V) (k • v) = Quotient.mk (orbitRel K V) v
      from Quotient.sound ⟨k, rfl⟩)

variable (s : OrbitSection K V)

def delta (k : K) (v : V) := (s.move (k • v))⁻¹ * k * s.move v

theorem delta_mem (k : K) (v : V) : s.delta k v ∈ stabilizer K (s.base v) := by
  rw [mem_stabilizer_iff, delta, mul_smul, s.move_base, mul_smul, inv_smul_eq_iff]
  rw [← s.base_smul k v, s.move_base]

theorem delta_mul (k l : K) (v : V) :
    s.delta (k * l) v = s.delta k (l • v) * s.delta l v := by
  simp [delta, mul_smul, mul_assoc]

theorem move_smul_of_free (h : ∀ v : V, stabilizer K v = ⊥) (k : K) (v : V) :
    s.move (k • v) = k * s.move v := by
  have hd := s.delta_mem k v
  rw [h, Subgroup.mem_bot, delta, mul_assoc, inv_mul_eq_one] at hd
  exact hd

end OrbitSection

/-- A crossed homomorphism on the action groupoid together with its projection. -/
structure VertexCocycle (π : F →* K) (V : Type v) [MulAction K V] where
  move : V → K
  val : K → V → F
  project : ∀ k v, π (val k v) = (move (k • v))⁻¹ * k * move v
  mul : ∀ k l v, val (k * l) v = val k (l • v) * val l v

theorem free_subgroup_lift {π : F →* K} (hπ : Function.Surjective π)
    (H : Subgroup K) [IsFreeGroup H] :
    ∃ f : H →* F, ∀ h : H, π (f h) = h.val := by
  choose t ht using fun a : IsFreeGroup.Generators H => hπ (IsFreeGroup.of a).val
  let f : H →* F := IsFreeGroup.lift t
  have he : π.comp f = H.subtype := by
    apply IsFreeGroup.ext_hom
    intro a
    change π (IsFreeGroup.lift t (IsFreeGroup.of a)) = (IsFreeGroup.of a).val
    rw [IsFreeGroup.lift_of, ht]
  exact ⟨f, fun h => DFunLike.congr_fun he h⟩

theorem vertexCocycle_nonempty {π : F →* K} (hπ : Function.Surjective π)
    (hfree : ∀ v : V, IsFreeGroup (stabilizer K v)) :
    Nonempty (VertexCocycle π V) := by
  classical
  let _ : ∀ v : V, IsFreeGroup (stabilizer K v) := hfree
  let s := OrbitSection.choose K V
  choose f hf using fun v : V => free_subgroup_lift hπ (stabilizer K v)
  let c (v : V) (a : K) := if h : a ∈ stabilizer K v then f v ⟨a, h⟩ else 1
  have hc (v : V) (a b : K) (ha : a ∈ stabilizer K v) (hb : b ∈ stabilizer K v) :
      c v (a * b) = c v a * c v b := by
    simp only [c, dif_pos ha, dif_pos hb, dif_pos ((stabilizer K v).mul_mem ha hb)]
    exact map_mul (f v) ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨⟨s.move, fun k v => c (s.base v) (s.delta k v), ?_, ?_⟩⟩
  · intro k v
    dsimp only [c]
    rw [dif_pos (s.delta_mem k v)]
    exact hf _ _
  · intro k l v
    rw [s.delta_mul, s.base_smul]
    exact hc _ _ _ (by rw [← s.base_smul l v]; exact s.delta_mem _ _) (s.delta_mem l v)

end Parafree
