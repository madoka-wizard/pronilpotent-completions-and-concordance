module

public import Parafree.HmlStarExtension
public import Parafree.ProTree
public import Parafree.AffineApplications
public import Parafree.HmlAdicLemmaEight
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## An actual equivariant embedding of the cosets in a tree
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Fractions

variable {G K : Type} [Group G] [Group K] {i : K →* G} {H : Subgroup G}
    (E : Pro.AffineImage i H)

def onCosets : (G ⧸ H) ↪ E.V where
  toFun := Quotient.lift E.val (fun a b h =>
    (E.eq a b).mpr (QuotientGroup.leftRel_apply.mp h))
  inj' := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        intro h
        exact QuotientGroup.eq.mpr ((E.eq x y).mp h)

theorem onCosets_smul (k : K) (x : G ⧸ H) :
    onCosets E (i k • x) = k • onCosets E x := by
  induction x using QuotientGroup.induction_on with
  | H x => exact E.move k x

structure CosetTree (i : K →* G) (H : Subgroup G) where
  X : Type
  [action : MulAction K X]
  T : RootedTree X
  [edge : MulAction K T.Edge]
  compatible : T.Compatible K
  free : ∀ e : T.Edge, stabilizer K e = ⊥
  map : (G ⧸ H) ↪ X
  equivariant : ∀ (k : K) (x : G ⧸ H), map (i k • x) = k • map x

attribute [instance] CosetTree.action CosetTree.edge

include E in
theorem cosetTree [Countable K] (hr : ∀ p : ℕ, p.Prime → ResiduallyP K p) :
    Nonempty (CosetTree i H) := by
  obtain ⟨W⟩ := extend Nat.prime_two E.world
    (noFiniteSubgroups_of_residually_all_primes hr) (hr 2 Nat.prime_two)
  exact ⟨⟨W.X,W.T,W.compatible,W.free,(onCosets E).trans W.map,fun k x =>
    (congrArg W.map (onCosets_smul E k x)).trans (W.equivariant k _)⟩⟩

theorem lemma23 {α : Type} {p : ℕ} {e : G →* Pro.P α} {M : Model G p}
    [Group.FG G] [Nontrivial G] (h : Pro.Compatible e M)
    (A : Subgroup G) (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤) :
    ∃ (T : Tower G) (S : System T M) (m : ℕ) (L : Window S m)
      (r : (G ⧸ T.H m) → G),
      (∀ g, ∃ t, ∃ a ∈ T.H m, g = a*r t) ∧ IsFreeGroup L.W.char.ker ∧
      Pro.OpenAt p e (T.H m) ∧ Function.Surjective L.W.char ∧
      Nonempty (CosetTree (kernelInclusion L.W.char) (Pro.dClosure M.act A)) ∧
      ∀ x ∈ D, x ∈ S.ring 0 m ∧ ∀ t, L.Ready (x * M.act (r t)⁻¹) := by
  have : Countable G := countable_fg G
  obtain ⟨T,S,m,L,r,hrep,hf,ho,⟨E⟩,hd⟩ := h.local_tree A D hD
  refine ⟨T,S,m,L,r,hrep,hf,ho,L.W.surjective L.onto,cosetTree E ?_,hd⟩
  exact Pro.residual_sub (e := e.comp (kernelInclusion L.W.char))
    (h.injective.comp (kernelInclusion_injective _))

end Parafree.Adic.Star

end

/-!
## The tree and the fixed vertices in Lemma 8.1
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Fractions

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {A : Family M.act} {L : Window P m}

theorem lemma81 [Group.FG G] (h : Rigid G) (hr : ResiduallyP G p)
    (R : Prepared L A) :
    ∃ (E : Extension L.W.char.ker R.cocycle.Vertex) (j : Large G → E.X),
      Function.Injective j ∧
      (∀ C, inside L.W.char C ≠ ⊥ ∧
        ∀ y, inside L.W.char C ≤ stabilizer L.W.char.ker y ↔ y = j C) ∧
      (∀ C, stabilizer L.W.char.ker (j C) = inside L.W.char C) ∧
      (∀ (a : L.W.char.ker) (C : Large G), j (kernelInclusion L.W.char a • C) = a • j C) ∧
      ∀ y ∉ Set.range j, IsCyclic (stabilizer L.W.char.ker y) := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  have : Countable G := countable_fg G
  have ht := h.tf.of_injective _ (kernelInclusion_injective L.W.char)
  obtain ⟨E⟩ := extend P.prime R.cocycle.world ht
    (Almost.on_subgroup hr (kernelInclusion_injective _))
  obtain ⟨j,hj,hv,hs,he,hc⟩ := Adic.lemma81 h R
  refine ⟨E,E.map ∘ j,E.map.injective.comp hj,
    fun C => ⟨(hv C).1,E.fixed ht (hv C).1 (hs C).ge⟩,
    fun C => (E.stab (j C)).trans (hs C),?_,?_⟩
  · intro a C
    rw [Function.comp_apply,Function.comp_apply,he,E.equivariant]
  · intro y hy
    by_cases hmem : y ∈ Set.range E.map
    · obtain ⟨z,rfl⟩ := hmem
      rw [E.stab]
      apply hc
      rintro ⟨C,rfl⟩
      exact hy ⟨C,rfl⟩
    exact E.outside y hmem

end Parafree.Adic.Star

end
