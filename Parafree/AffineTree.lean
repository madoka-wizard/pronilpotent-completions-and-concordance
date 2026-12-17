module

public import Parafree.TreeSplitting
public import Parafree.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finsupp.SMul

/-!
# Affine actions on free group-ring modules and the tree step

The external almost stability assertion is separated from the algebraic
argument turning its output into a free group.
-/

@[expose] public section

namespace Parafree

open MulAction

universe u v w

variable {K : Type u} [Group K] {J : Type v} {p : ℕ}

abbrev GroupRing (K : Type u) [Group K] (p : ℕ) := MonoidAlgebra (ZMod p) K

noncomputable abbrev regular (K : Type u) [Group K] (p : ℕ) : K →* GroupRing K p :=
  MonoidAlgebra.of (ZMod p) K

/-- A crossed homomorphism to a free module, with its given basis. -/
structure FreeCocycle (K : Type u) [Group K] (p : ℕ) (J : Type v) where
  val : K → J →₀ GroupRing K p
  mul : ∀ g h : K, val (g * h) = val g + regular K p g • val h

namespace FreeCocycle

variable (c : FreeCocycle K p J)

theorem one : c.val 1 = 0 := by
  have he := c.mul 1 1
  rw [one_mul, map_one, one_smul] at he
  exact add_right_cancel ((zero_add (c.val 1)).trans he) |>.symm

/-- A separate type to keep the affine and linear actions distinct. -/
@[ext] structure Vertex (_c : FreeCocycle K p J) where
  coord : J →₀ GroupRing K p

noncomputable instance : MulAction K c.Vertex where
  smul g v := ⟨regular K p g • v.coord + c.val g⟩
  one_smul v := by
    apply Vertex.ext
    change regular K p 1 • v.coord + c.val 1 = v.coord
    rw [map_one, one_smul, c.one, add_zero]
  mul_smul g h v := by
    apply Vertex.ext
    change regular K p (g * h) • v.coord + c.val (g * h) =
      regular K p g • (regular K p h • v.coord + c.val h) + c.val g
    rw [map_mul, c.mul, mul_smul, smul_add, add_assoc, add_comm (c.val g)]

theorem fixed {g : K} {v : c.Vertex} (hg : g ∈ stabilizer K v) (j : J) :
    regular K p g * v.coord j + c.val g j = v.coord j := by
  have he := congrArg (fun w : c.Vertex => w.coord j) (mem_stabilizer_iff.mp hg)
  exact he

/-- The conclusion of the affine case of almost stability for this cocycle. -/
def HasTree : Prop :=
  ∃ (T : RootedTree c.Vertex) (_ : MulAction K T.Edge),
    T.Compatible K ∧ ∀ e : T.Edge, Finite (stabilizer K e)

end FreeCocycle

/-- Free-module case of the almost stability theorem used on page 3. -/
def AffineAlmostStability (K : Type u) [Group K] (p : ℕ) : Prop :=
  ∀ (J : Type v) (c : FreeCocycle K p J), c.HasTree

/-- Torsion freeness in terms of finite subgroups. -/
def NoFiniteSubgroups (K : Type u) [Group K] : Prop :=
  ∀ (H : Subgroup K), Finite H → H = ⊥

theorem noFiniteSubgroups_of_residually_all_primes
    (h : ∀ p : ℕ, p.Prime → ResiduallyP K p) : NoFiniteSubgroups K :=
  fun H _ => eq_bot_of_finite_subgroup_of_residually_all_primes h H

theorem NoFiniteSubgroups.of_injective {G : Type w} [Group G]
    (h : NoFiniteSubgroups G) (f : K →* G) (hf : Function.Injective f) :
    NoFiniteSubgroups K := by
  intro H hH
  let _ : Finite (H.map f) := Finite.of_equiv _ (H.equivMapOfInjective f hf).toEquiv
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have he : f x ∈ H.map f := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  rw [h (H.map f) inferInstance, Subgroup.mem_bot] at he
  exact hf (he.trans f.map_one.symm)

theorem NoFiniteSubgroups.free_cyclic (h : NoFiniteSubgroups K)
    (H : Subgroup K) (hc : IsCyclic H) : IsFreeGroup H := by
  rcases finite_or_infinite H with hfin | hinf
  · rw [h H hfin]
    exact IsFreeGroup.ofMulEquiv
      (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* (⊥ : Subgroup K))
  · exact IsFreeGroup.ofMulEquiv
      ((FreeGroup.mulEquivIntOfUnique (α := Unit)).trans (intCyclicMulEquiv (G := H)))

theorem FreeCocycle.HasTree.isFreeGroup {c : FreeCocycle K p J}
    (ht : c.HasTree) (hf : NoFiniteSubgroups K)
    (hs : ∀ v : c.Vertex, IsCyclic (stabilizer K v)) :
    IsFreeGroup K := by
  obtain ⟨T, act, hc, he⟩ := ht
  exact T.isFreeGroup hc (fun v => hf.free_cyclic _ (hs v)) (fun e => hf _ (he e))

end Parafree
