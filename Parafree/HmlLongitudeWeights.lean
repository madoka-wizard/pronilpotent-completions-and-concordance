module

public import Parafree.HmlAngleTransport

/-!
# Integral meridian characters and longitudinal degrees
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Orr Multiplicative

variable {α : Type} [DecidableEq α] (D : Diagram α)

def colour (i : α) : D.presentation.GroupOf →* Turns :=
  (D.universal _ (D.weight_rel i)).exists.choose

theorem colour_arc (i : α) (w : FreeGroup (Arc D.count)) :
    colour D i (D.presentation.arc w) = D.weight i w :=
  DFunLike.congr_fun (D.universal _ (D.weight_rel i)).exists.choose_spec w

theorem colour_meridian (i j : α) :
    colour D i (D.presentation.m (FreeGroup.of j)) = ofAdd (if j = i then 1 else 0) := by
  rw [D.presentation.m_of,colour_arc,D.weight_of]
  rfl

theorem colour_preferred (i : α) : colour D i (D.presentation.longitude i) = 1 := by
  rw [Wirtinger.longitude,Wirtinger.longitudeWord,map_mul,map_zpow,← D.presentation.m_of,
    map_mul,map_zpow,colour_meridian,if_pos rfl,colour_arc]
  apply toAdd.injective
  change ((ofAdd (1 : ℤ)) ^ (-D.self i) * D.weight i (D.successive i (D.count i))).toAdd = _
  rw [toAdd_mul,toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,Int.cast_id,mul_one,D.weight_last,
    neg_add_cancel,toAdd_one]

theorem colour_twist (i : α) (d : ℤ) :
    colour D i (D.presentation.longitude i * D.presentation.m (FreeGroup.of i) ^ d) =
      ofAdd d := by
  rw [map_mul,map_zpow,colour_preferred,colour_meridian,if_pos rfl,one_mul]
  exact toAdd.injective (by rw [toAdd_zpow,toAdd_ofAdd,toAdd_ofAdd,zsmul_eq_mul,
    Int.cast_id,mul_one])

theorem colour_unique (i : α) (ψ : D.presentation.GroupOf →* Turns)
    (h : ∀ j, ψ (D.presentation.m (FreeGroup.of j)) = ofAdd (if j = i then 1 else 0)) :
    ψ = colour D i := by
  have ht : ψ.comp D.presentation.m = (colour D i).comp D.presentation.m := by
    apply FreeGroup.ext_hom
    intro j
    exact (h j).trans (colour_meridian D i j).symm
  apply MonoidHom.ext
  intro x
  obtain ⟨w,hw⟩ := D.presentation.full_meridians x
  rw [← Abelianization.lift_apply_of ψ,← Abelianization.lift_apply_of (colour D i),← hw,
    Abelianization.lift_apply_of,Abelianization.lift_apply_of]
  exact DFunLike.congr_fun ht w

variable {m : ℕ}

/-- Marking one end only. The preferred longitude can have arbitrary
normal winding. Its degree along the oriented component is one. -/
structure Peripheral (D : Diagram α) (S : Set (I × Round 3))
    (j : C(TorusCollar m,↥S)) (x : α → TorusCollar m) where
  o : ↥S
  identify : D.presentation.GroupOf ≃* FundamentalGroup ↥S o
  route (i) : Path o (j (x i))
  meridian (i) : FundamentalGroup.fundamentalGroupMulEquivOfPath (route i)
    (identify (D.presentation.m (FreeGroup.of i))) =
      FundamentalGroup.map j (x i) (TorusCollar.meridian (x i))
  longitude (i) : ∃ g : FundamentalGroup (TorusCollar m) (x i),
    (TorusCollar.degrees (x i) g).2 = ofAdd 1 ∧
    FundamentalGroup.fundamentalGroupMulEquivOfPath (route i)
      (identify (D.presentation.longitude i)) = FundamentalGroup.map j (x i) g

namespace Peripheral

variable {D} {S : Set (I × Round 3)}
    {j : C(TorusCollar m,↥S)} {x : α → TorusCollar m} (M : Peripheral D S j x)

def readAt (i : α) :=
  M.identify.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath (M.route i))

theorem parallel_exists (i : α) : ∃ k : ℤ,
    M.readAt i (D.presentation.longitude i) =
      FundamentalGroup.map j (x i) (TorusCollar.parallel (x i) k) := by
  obtain ⟨g,hg,he⟩ := M.longitude i
  obtain ⟨k,rfl⟩ := TorusCollar.of_degree_one _ g hg
  exact ⟨k,he⟩

def offset (i : α) := (M.parallel_exists i).choose

theorem parallel (i : α) : M.readAt i (D.presentation.longitude i) =
    FundamentalGroup.map j (x i) (TorusCollar.parallel (x i) (M.offset i)) :=
  (M.parallel_exists i).choose_spec

theorem change_parallel (i : α) (k : ℤ) :
    M.readAt i (D.presentation.longitude i *
      D.presentation.m (FreeGroup.of i) ^ (k - M.offset i)) =
      FundamentalGroup.map j (x i) (TorusCollar.parallel (x i) k) := by
  have hm : M.readAt i (D.presentation.m (FreeGroup.of i)) =
      FundamentalGroup.map j (x i) (TorusCollar.meridian (x i)) := M.meridian i
  rw [map_mul,map_zpow,M.parallel,hm,TorusCollar.twist _ (M.offset i) k,map_mul,map_zpow]

end Peripheral

end Parafree.Pro.Homology.Transport

end

