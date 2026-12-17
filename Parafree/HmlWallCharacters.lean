module

public import Parafree.HmlCircleFilling

/-!
# A homomorphism killing the meridian factors through the longitude on the torus
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing

def around (x : Torus) : FundamentalGroup Torus x :=
  (pairGroup x).symm (1,once x.2)

def along (x : Torus) : FundamentalGroup Torus x :=
  (pairGroup x).symm (generator (windingNumber x.1),1)

theorem commute (x : Torus) : Commute (around x) (along x) := by
  apply (pairGroup x).injective
  rw [map_mul,map_mul,around,along,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact Prod.ext (by simp) (by simp)

theorem parallel_degree (x : Torus) (k : ℤ) :
    FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x (along x * around x ^ k)
      = generator (windingNumber x.1) := by
  change (pairGroup x _).1 = _
  rw [map_mul,map_zpow,around,along,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  change generator (windingNumber x.1) * (1 : FundamentalGroup MeridianCircle x.1) ^ k = _
  rw [one_zpow,mul_one]

variable {G : Type} [Group G]

theorem same_longitude (x : Torus) (q : FundamentalGroup Torus x →* G)
    (h : q (around x) = 1) (a b : FundamentalGroup Torus x)
    (he : FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x a =
      FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x b) :
    q a = q b := by
  have ht : (pairGroup x (a * b⁻¹)).1 = 1 := by
    change FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x (a * b⁻¹) = _
    rw [map_mul,map_inv,he,mul_inv_cancel]
    rfl
  obtain ⟨k,hk⟩ := generator_powers (turns x.2) (pairGroup x (a * b⁻¹)).2
  have hz : a * b⁻¹ = around x ^ k := by
    apply (pairGroup x).injective
    rw [map_zpow,around,MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ hk.symm
    exact ht.trans (one_zpow k).symm
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul,hz,map_zpow,h,one_zpow]

end CircleLink

end Parafree.Pro.Homology.Transport

end

