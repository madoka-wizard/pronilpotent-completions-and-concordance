module

public import Parafree.FreeKernel
public import Parafree.CosetIdeal
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# The separating derivation

Use the diagonal map into the product of the localized quotients for all
maximal abelian subgroups. Passing to the span of the values keeps the
ambient module finite dimensional. This variant needs neither a chosen
basis nor a noncommutative tensor product implementation.
-/

@[expose] public section

namespace Parafree

universe u v w

variable {G : Type u} [Group G] {p : ℕ} {D : Type v} [DivisionRing D]

def MaximalAbelian (C : Subgroup G) : Prop :=
  (∀ a ∈ C, ∀ b ∈ C, Commute a b) ∧
  ∀ H : Subgroup G, C ≤ H → (∀ a ∈ H, ∀ b ∈ H, Commute a b) → H ≤ C

theorem CyclicCentralizers.maximal (hc : CyclicCentralizers G) {g : G} (hg : g ≠ 1) :
    MaximalAbelian (Subgroup.centralizer ({g} : Set G)) := by
  let C := Subgroup.centralizer ({g} : Set G)
  let _ : IsCyclic C := hc g hg
  constructor
  · intro a ha b hb
    exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : C) ⟨b, hb⟩)
  · intro H hCH hH y hy
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact hH y hy g (hCH (Subgroup.mem_centralizer_singleton_iff.mpr rfl))

/-- The embedding of I_G / kG I_C into a D-vector space, pulled back to I_G.
In particular the kernel condition is an equality, not just one inclusion. -/
structure CosetLocalization (ρ : GroupRing G p →+* D) (C : Subgroup G) where
  Space : Type w
  [additive : AddCommGroup Space]
  [scalars : Module D Space]
  map : augIdeal G p →+ Space
  equivariant : ∀ a : GroupRing G p, ∀ x : augIdeal G p, map (a • x) = ρ a • map x
  kernel : ∀ x : augIdeal G p, map x = 0 ↔ x.val ∈ cosetIdeal C p

attribute [instance] CosetLocalization.additive CosetLocalization.scalars

variable {ρ : GroupRing G p →+* D}

/-- The conclusion about the augmentation quotient used from
Jaikin-Zapirain–Morales, Proposition 2.10, in the case of equal groups. -/
def LocalizesAbelian (ρ : GroupRing G p →+* D) : Prop :=
  ∀ C : Subgroup G, MaximalAbelian C → Nonempty (CosetLocalization.{u,v,w} ρ C)

theorem CosetLocalization.detect {C : Subgroup G} (L : CosetLocalization ρ C)
    (hp : p.Prime) (x : G) : L.map (deltaAug p x) = 0 ↔ x ∈ C :=
  (L.kernel _).trans (augDiff_mem_cosetIdeal_iff hp C x)

theorem CosetLocalization.product {C : Subgroup G} (L : CosetLocalization ρ C)
    (x y : G) : L.map (deltaAug p (x * y)) =
      L.map (deltaAug p x) + ρ (regular G p x) • L.map (deltaAug p y) := by
  rw [deltaAug_mul, map_add, L.equivariant]

theorem separating_of_localization (hp : p.Prime) (hc : CyclicCentralizers G)
    (h : LocalizesAbelian.{u,v,w} ρ) :
    ∃ (Y : Type (max u w)) (_ : AddCommGroup Y) (_ : Module D Y)
      (δ : SeparatingDerivation G D Y), δ.act = ρ.toMonoidHom.comp (regular G p) := by
  let I := {g : G // g ≠ 1}
  let C (i : I) := Subgroup.centralizer ({i.val} : Set G)
  let L (i : I) := Classical.choice (h (C i) (hc.maximal i.property))
  let Y := (i : I) → (L i).Space
  let d : G → Y := fun g i => (L i).map (deltaAug p g)
  refine ⟨Y, inferInstance, inferInstance, ⟨ρ.toMonoidHom.comp (regular G p), d, ?_, ?_⟩, rfl⟩
  · intro g k
    funext i
    exact (L i).product _ _
  · intro g k hg t he
    let i : I := ⟨g, hg⟩
    have hz : d g i = 0 := ((L i).detect hp g).mpr
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have hk : d k i = 0 := by
      have hh : d k i = t • d g i := congrFun he i
      rw [hh, hz, smul_zero]
    exact (Subgroup.mem_centralizer_singleton_iff.mp
      (((L i).detect hp k).mp hk)).symm

namespace SeparatingDerivation

variable {Y : Type w} [AddCommGroup Y] [Module D Y] (δ : SeparatingDerivation G D Y)

theorem one : δ.val 1 = 0 := by
  have he := δ.product 1 1
  rw [one_mul, map_one, one_smul] at he
  exact (add_right_cancel ((zero_add (δ.val 1)).trans he)).symm

noncomputable def span : Submodule D Y := Submodule.span D (Set.range δ.val)

theorem mem_span (x : G) : δ.val x ∈ δ.span := Submodule.subset_span ⟨x, rfl⟩

theorem span_of_generators {S : Set G} (hS : Submonoid.closure S = ⊤) :
    Submodule.span D (δ.val '' S) = δ.span := by
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ Submonoid.closure S := by rw [hS]; exact Submonoid.mem_top g
  let P := Submodule.span D (δ.val '' S)
  change δ.val g ∈ P
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | one => rw [δ.one]; exact P.zero_mem
  | mul x y _ _ hx hy => rw [δ.product]; exact P.add_mem hx (P.smul_mem _ hy)

theorem finite_span [Group.FG G] : Module.Finite D δ.span := by
  obtain ⟨S, hS, hf⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp
    (inferInstance : Group.FG G))
  exact Module.Finite.of_fg ((δ.span_of_generators hS) ▸ Submodule.fg_span (hf.image _))

noncomputable def restrictSpan : SeparatingDerivation G D δ.span where
  act := δ.act
  val x := ⟨δ.val x, δ.mem_span x⟩
  product x y := Subtype.ext (δ.product x y)
  separates x y hx t he := δ.separates x y hx t (congrArg Subtype.val he)

end SeparatingDerivation

end Parafree
