module

public import Parafree.HmlBases
import Lean.Elab.Tactic.Omega

/-!
# The homology theorem for the integral pronilpotent completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open CategoryTheory.Limits Surface Family Simultaneous

universe u

/-- Homological dimension at most n, tested on every left representation. -/
def dimensionBounds (k G : Type u) [CommRing k] [Group G] : Set ℕ :=
  {n | ∀ M : Rep.{u} k G, ∀ j, n < j → IsZero (groupHomology M j)}

theorem sharp {k α : Type u} [CommRing k] (h : Nontrivial (second k (P α))) :
    IsLeast (dimensionBounds k (P α)) 2 := by
  constructor
  · intro M j hj
    exact vanishes (e := MonoidHom.id _) Function.injective_id M j hj
  · intro n hn
    by_contra! hlt
    have := ModuleCat.subsingleton_of_isZero (hn (Surface.trivial k (P α)) 2 hlt)
    obtain ⟨x,y,hne⟩ := h
    exact hne (Subsingleton.elim x y)

theorem homological_dimension (α : Type u) [Nontrivial α] :
    IsLeast (dimensionBounds (ULift.{u} ℤ) (P α)) 2 :=
  sharp (second_nontrivial α)

theorem second_nontrivial_int (α : Type) [Nontrivial α] :
    Nontrivial (second ℤ (P α)) := by
  obtain ⟨z,hz⟩ := all_primes_int α
  by_contra! h
  apply cant_count
  apply (hz 2 Nat.prime_two (fun _ => false)).mono
  intro s _
  exact ⟨0,by rw [Subsingleton.elim (z s) (z (fun _ => false)),sub_self,smul_zero]⟩

theorem hd_int (α : Type) [Nontrivial α] : IsLeast (dimensionBounds ℤ (P α)) 2 :=
  sharp (second_nontrivial_int α)

theorem subgroup_torsionFree {α : Type u} (B : Subgroup (P α)) :
    IsAddTorsionFree (second (ULift.{u} ℤ) B) := by
  have : IsAddTorsionFree (ULift.{u} ℤ) := by
    constructor
    intro m hm x y he
    exact ULift.ext _ _ (nsmul_right_injective hm
      (show m • x.down = m • y.down from congrArg ULift.down he))
  exact second_torsionFree B.subtype_injective (Surface.trivial _ _)

/-- The theorem on page 1, with the compatibility of the bases from section 4.
The two direct sums have index set Bits, of cardinality 2^aleph0 by continuum_eq. -/
theorem main (α : Type) :
    (∀ B : Subgroup (P α), ∀ M : Rep.{0} ℤ B, ∀ n : ℕ, 3 ≤ n →
      IsZero (groupHomology M n)) ∧
    (∀ B : Subgroup (P α), IsAddTorsionFree (second ℤ B)) ∧
    (Nontrivial α → IsLeast (dimensionBounds ℤ (P α)) 2) ∧
    (Finite α → Nontrivial α →
      ∃ (i : (Bits →₀ ℤ) →+ second ℤ (P α)) (q : second ℤ (P α) →+ (Bits →₀ ℚ)),
        Function.Injective i ∧ Function.Exact i q ∧ Function.Surjective q ∧
          ∀ m : ℕ, 2 ≤ m → ∃ b : Module.Basis Bits (ZMod m) (second (ZMod m) (P α)),
            ∀ s, b s = reduce m (P α) (i (Finsupp.single s 1))) :=
  ⟨fun B => on_subgroup B,fun B => second_torsionFree B.subtype_injective (Surface.trivial _ _),
    fun _ => hd_int α,fun _ _ => simultaneous α⟩

theorem modular_basis (α : Type) [Finite α] [Nontrivial α] (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (Module.Basis Bits (ZMod m) (second (ZMod m) (P α))) := by
  obtain ⟨_,_,_,_,_,hb⟩ := simultaneous α
  obtain ⟨b,_⟩ := hb m hm
  exact ⟨b⟩

end Parafree.Pro.Homology
