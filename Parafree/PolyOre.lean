module

public import Parafree.CosetBasis
public import Parafree.ModelHull
import Lean.Elab.Tactic.Omega

/-!
# Left common multiples over all intermediate quotients
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} [H.Normal]

theorem poly_ore (J : Subgroup G) (hi : Independent σ H) (hv : VirtAb (G ⧸ H)) :
    LeftOre (polynomials σ H J) := by
  let q := QuotientGroup.mk' H
  let Q := J.map q
  have hex (i : Q) : ∃ g ∈ J, q g = i.val := Subgroup.mem_map.mp i.property
  choose t ht he using hex
  have iff' (g h : G) : g*h⁻¹ ∈ H ↔ q g = q h := by
    rw [← QuotientGroup.eq_one_iff]
    change q (g*h⁻¹) = 1 ↔ _
    rw [map_mul,map_inv,mul_inv_eq_one]
  refine poly_left_ore hi (hv.subgroup Q).smallGrowth ht ?_ ?_ ?_
  · intro g hg
    let i : Q := ⟨q g,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩
    exact ⟨i,(iff' _ _).mpr (he i).symm⟩
  · intro i j h
    exact Subtype.ext ((he i).symm.trans (((iff' _ _).mp h).trans (he j)))
  intro i j
  rw [iff',map_mul,he,he,he]
  rfl

theorem Tower.over (T : Tower G) {j : ℕ} (hj : T.N j ≤ H) : VirtAb (G ⧸ H) := by
  refine T.virtAb_of_kernel (i := j) _ (QuotientGroup.mk'_surjective H) ?_
  rw [QuotientGroup.ker_mk']
  exact (T.antitone (Nat.le_succ j)).trans hj

end Parafree.Fractions
