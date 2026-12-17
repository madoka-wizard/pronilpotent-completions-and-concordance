module

public import Parafree.HmlEndCharts

/-!
# Two integer windings on a peripheral torus and all possible lifts of a parallel
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem discrete_pi (X : Type) [TopologicalSpace X] [DiscreteTopology X] : TrivialPi X := by
  intro x
  have hz (a : FundamentalGroup X x) : a = cls (Path.refl x) := by
    obtain ⟨p,rfl⟩ := cls_surj a
    apply congrArg cls
    apply Path.ext
    funext t
    exact (isPreconnected_range p.continuous).subsingleton
      (mem_range_self t) ⟨0,p.source⟩
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

def secondMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,Y) :=
  ⟨Prod.snd,continuous_snd⟩

open Path.Homotopic in
def pairGroup (x : X × Y) :
    FundamentalGroup (X × Y) x ≃* FundamentalGroup X x.1 × FundamentalGroup Y x.2 := by
  let f := (FundamentalGroup.map (fstMap X Y) x).prod (FundamentalGroup.map (secondMap X Y) x)
  apply MulEquiv.ofBijective f
  constructor
  · intro a b h
    have hl : projLeft (FundamentalGroup.toPath a) = projLeft (FundamentalGroup.toPath b) :=
      congrArg Prod.fst h
    have hr : projRight (FundamentalGroup.toPath a) = projRight (FundamentalGroup.toPath b) :=
      congrArg Prod.snd h
    change FundamentalGroup.toPath a = FundamentalGroup.toPath b
    rw [← prod_projLeft_projRight (FundamentalGroup.toPath a),
      ← prod_projLeft_projRight (FundamentalGroup.toPath b),hl,hr]
  rintro ⟨a,b⟩
  exact ⟨FundamentalGroup.fromPath (prod (FundamentalGroup.toPath a) (FundamentalGroup.toPath b)),
    Prod.ext (projLeft_prod _ _) (projRight_prod _ _)⟩

def dropDiscrete [DiscreteTopology X] (x : X × Y) :
    FundamentalGroup (X × Y) x ≃* FundamentalGroup Y x.2 := by
  let e := pairGroup x
  apply MulEquiv.ofBijective ((MonoidHom.snd _ _).comp e.toMonoidHom)
  constructor
  · exact fun _ _ h => e.injective (Prod.ext ((discrete_pi X x.1).elim _ _) h)
  intro a
  exact ⟨e.symm (1,a),congrArg Prod.snd (e.apply_symm_apply (1,a))⟩

abbrev TorusCollar (m : ℕ) := Framing.Fiber MeridianCircle m planeRadii

abbrev Turns := Multiplicative ℤ

namespace TorusCollar

variable {m : ℕ} (x : TorusCollar m)

def degrees : FundamentalGroup (TorusCollar m) x ≃* Turns × Turns :=
  (dropDiscrete x).trans ((pairGroup x.2).trans
    ((rimGroup radialCoords (by
      have := width_contractible
      exact contractible_pi _) x.2.1).prodCongr (windingNumber x.2.2)))

def meridian := (degrees x).symm (Multiplicative.ofAdd 1,1)

def parallel (k : ℤ) := (degrees x).symm (Multiplicative.ofAdd k,Multiplicative.ofAdd 1)

theorem of_degree_one (g : FundamentalGroup (TorusCollar m) x)
    (h : (degrees x g).2 = Multiplicative.ofAdd 1) : ∃ k, parallel x k = g := by
  refine ⟨(degrees x g).1.toAdd,(degrees x).injective ?_⟩
  rw [parallel,MulEquiv.apply_symm_apply]
  exact Prod.ext rfl h.symm

theorem twist (a b : ℤ) : parallel x b = parallel x a * meridian x ^ (b-a) := by
  apply (degrees x).injective
  rw [map_mul,map_zpow,parallel,parallel,meridian,MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    simp [toAdd_mul,toAdd_zpow]
  simp

end TorusCollar

end Parafree.Pro.Homology.Transport

end

