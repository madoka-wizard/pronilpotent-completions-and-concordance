module

public import Parafree.IdealCoinvariants
public import Parafree.RepSequence

/-!
# Injectivity after taking coinvariants in the presentation of I(H)
-/

@[expose] public section

noncomputable section

namespace Parafree.Bounds

open CategoryTheory Representation Relative
open scoped MonoidAlgebra

attribute [local instance 2000] Rep.hV2

universe u v

variable {G : Type u} [Group G]

theorem invariant_zero {A : Rep.{u} ZCoeff.{u} G}
    {M : Type v} [AddCommGroup M] (f : A →+ M)
    (hf : ∀ (g : G) (a : A), f (A.ρ g a) = f a)
    (x : A) (hx : Coinvariants.mk A.ρ x = 0) : f x = 0 := by
  rw [Coinvariants.mk_eq_zero, Coinvariants.ker] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨g,a⟩, rfl⟩ := hy
    exact (map_sub f _ _).trans (sub_eq_zero.mpr (hf g a))
  | zero => exact f.map_zero
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have hh : (a.down : ZCoeff.{u}) = a := by ext; simp
    rw [← hh, Int.cast_smul_eq_zsmul, map_zsmul, hx, smul_zero]

theorem mono_relation {K H : Subgroup G} (s : Step K H) (h : s.NoFixed) :
    Mono ((Rep.coinvariantsFunctor ZCoeff.{u} G).map
      (hom ZCoeff G (s.relation ZCoeff))) := by
  let A := asRep ZCoeff G (integral K)
  let B := asRep ZCoeff G (integral K × (ZCoeff.{u})[G])
  let f : A ⟶ B := hom ZCoeff G (s.relation ZCoeff)
  apply (ModuleCat.mono_iff_injective _).mpr
  change Function.Injective (Coinvariants.map A.ρ B.ρ f.hom)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective A.ρ z
  rw [Coinvariants.map_mk] at hz
  let q : integral K →+ A.ρ.Coinvariants := (Coinvariants.mk A.ρ).toAddMonoidHom
  have hq : Invariant q := fun g y => Coinvariants.mk_self_apply A.ρ g y
  refine s.kill_invariants h x ?_ q hq
  intro π hπ
  let p : B →+ Ab K := π.comp (AddMonoidHom.fst _ _)
  have hp : ∀ (g : G) (y : B), p (B.ρ g y) = p y :=
    fun g y => hπ g (show integral K × (ZCoeff.{u})[G] from y).1
  exact invariant_zero (A := B) p hp _ hz

end Parafree.Bounds
