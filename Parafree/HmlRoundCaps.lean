module

public import Parafree.HmlEquator

/-!
# Simply connected standard spheres and explicit contractions of the caps
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

theorem round_path (n : ℕ) : PathConnectedSpace (Round (n+1)) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [finrank_euclideanSpace,Fintype.card_fin]
  omega

theorem round_simple (n : ℕ) : SimplyConnectedSpace (Round (n+2)) := by
  have := round_path n
  have := round_path (n+1)
  have := Caps.side_contractible (roundChart (n+1)) abs_one
  have := Caps.side_contractible (roundChart (n+1)) (s := -1) (by norm_num)
  exact simple_of_trivial (trivial_of_caps
    (Caps.sphere_pieces (roundChart (n+1)) (round_basis n)))

namespace Caps

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X}

def tip (E : Type) [NormedAddCommGroup E] : BigBall E :=
  ⟨0,mem_closedBall_self (by norm_num)⟩

def scale (t : I) (x : BigBall E) : BigBall E := by
  refine ⟨t.val • x.val,mem_closedBall_zero_iff.mpr ?_⟩
  rw [norm_smul,Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
    (mem_closedBall_zero_iff.mp x.property)

def ballSlide (hs : IsCompact S) (u : ↥S ≃ₜ BigBall E) :
    Slide S S {(u.symm (tip E)).val} := by
  classical
  let H (t : I) (x : X) := if hx : x ∈ S then (u.symm (scale t (u ⟨x,hx⟩))).val else x
  have hH (t : I) (x : X) (hx : x ∈ S) :
      H t x = (u.symm (scale t (u ⟨x,hx⟩))).val := dif_pos hx
  refine ⟨H,hs,?_,?_,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let D := (univ : Set I) ×ˢ S
    have hd : Continuous (fun z : ↥D => z.val) := continuous_subtype_val
    have hm := u.continuous.comp (hd.snd.subtype_mk (fun z => z.property.2))
    have hc : Continuous (fun z : ↥D => scale z.val.1 (u ⟨z.val.2,z.property.2⟩)) :=
      ((continuous_subtype_val.comp hd.fst).smul
        (continuous_subtype_val.comp hm)).subtype_mk _
    apply (continuous_subtype_val.comp (u.symm.continuous.comp hc)).congr
    exact fun z => (hH z.val.1 z.val.2 z.property.2).symm
  · intro t x hx
    rw [hH t x hx]
    exact Subtype.property _
  · intro x hx
    have he (w : BigBall E) : scale 0 w = tip E := Subtype.ext (zero_smul ℝ w.val)
    rw [hH _ _ hx,he]
    exact ⟨rfl,Subtype.property _⟩
  · intro x hx
    have he (w : BigBall E) : scale 1 w = w := Subtype.ext (one_smul ℝ w.val)
    rw [hH _ _ hx,he,u.symm_apply_apply]
    rfl
  intro t x hx
  have he : x = (u.symm (tip E)).val := hx.1
  have ht : scale t (tip E) = tip E := Subtype.ext (smul_zero t.val)
  rw [hH _ _ hx.2,show (⟨x,hx.2⟩ : S) = u.symm (tip E) from Subtype.ext he,
    u.apply_symm_apply,ht]
  exact he.symm

def ofSphere [CompactSpace X] (e : X ≃ₜ Skin (ℝ × E)) [SimplyConnectedSpace (Skin E)]
    (h : LocalBasis (Skin E)) : Caps X := by
  have hb := belt_contractible
  exact {
    L := side e 1
    R := side e (-1)
    meet := sphere_pieces e h
    a := (ballChart e abs_one).symm (tip E)
    z := (ballChart e (s := -1) (by norm_num)).symm (tip E)
    first := ballSlide (side_closed e 1).isCompact (ballChart e abs_one)
    last := ballSlide (side_closed e (-1)).isCompact (ballChart e (s := -1) (by norm_num))
    band := trivial_product (beltChart e) (contractible_pi _) (simple_pi _) }

end Caps

def roundCaps (n : ℕ) : Caps (Round (n+3)) := by
  have := round_simple n
  exact Caps.ofSphere (roundChart (n+2)) (round_basis (n+1))

end Parafree.Pro.Homology.Transport

end

