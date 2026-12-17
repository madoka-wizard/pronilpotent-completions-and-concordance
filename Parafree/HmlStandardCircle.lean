module

public import Parafree.HmlWinding
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Analysis.Convex.Contractible

/-!
# The standard meridional circle and simply connected factors
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev MeridianCircle := AddCircle (1 : ℝ)

def integralTranslations : ℤ ≃+ AddSubgroup.zmultiples (1 : ℝ) := by
  let m := zmultiplesHom ℝ 1
  let t := m.codRestrict (AddSubgroup.zmultiples (1 : ℝ))
    (fun n => AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩)
  apply AddEquiv.ofBijective t
  constructor
  · intro a b h
    have he : a • (1 : ℝ) = b • (1 : ℝ) := congrArg Subtype.val h
    simp only [zsmul_eq_mul,mul_one] at he
    exact Int.cast_injective he
  intro z
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
  exact ⟨n,Subtype.ext hn⟩

def unopComm (A : Type) [CommGroup A] : Aᵐᵒᵖ ≃* A where
  toEquiv := MulOpposite.opEquiv.symm
  map_mul' a b := (MulOpposite.unop_mul a b).trans (mul_comm _ _)

def windingNumber (x : MeridianCircle) : FundamentalGroup MeridianCircle x ≃* Multiplicative ℤ := by
  let Z := AddSubgroup.zmultiples (1 : ℝ)
  let e := (QuotientAddGroup.mk'_surjective Z x).choose
  have he : (e : MeridianCircle) = x := (QuotientAddGroup.mk'_surjective Z x).choose_spec
  let h := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  let t := h.fundamentalGroupEquiv (x := x) ⟨e,he⟩
  exact (t.trans (unopComm _)).trans (AddEquiv.toMultiplicative integralTranslations.symm)

theorem simple_pi (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] : TrivialPi X := by
  intro x
  constructor
  intro a b
  obtain ⟨p,rfl⟩ := cls_surj a
  obtain ⟨q,rfl⟩ := cls_surj b
  exact Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic p q)

def rimGroup (e : X ≃ₜ MeridianCircle × Y) (h : TrivialPi Y) (x : X) :
    FundamentalGroup X x ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective _ (first_bij e h x)).trans (windingNumber _)

theorem generator_powers {A : Type} [Group A] (e : A ≃* Multiplicative ℤ) (y : A) :
    ∃ n : ℤ, generator e ^ n = y := by
  refine ⟨(e y).toAdd,e.injective ?_⟩
  rw [map_zpow,generator,e.apply_symm_apply,← ofAdd_zsmul]
  simp

theorem Replacement.circle_product {U V : Set X} {W Z : Set Y}
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {o : ↥(U ∩ V)} {p : ↥(W ∩ Z)} (d : Replacement U V W Z o p)
    {R : Type} [TopologicalSpace R] (e : ↥(W ∩ Z) ≃ₜ MeridianCircle × R) (h : TrivialPi R) :
    KillsExactly d.surgery {d.attaching (generator (rimGroup e h p))} :=
  d.circle _ (generator_powers _)

end Parafree.Pro.Homology.Transport

end

