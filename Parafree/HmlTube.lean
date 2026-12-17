module

public import Parafree.HmlRealAnnulus

/-!
# Product coordinates near the boundary of a tube

Only the two end faces need to be respected by the coordinates.
The height function in the interior can have critical points.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  {S U B : Set X}

def Slide.ofProduct (e : (I × F) ≃ₜ ↥S) (a : I)
    (hb : ∀ z, (e z).val ∈ B ↔ z.1 = a) (hs : IsCompact S) (hu : S ⊆ U) :
    Slide S U B := by
  classical
  let l (t : I) (z : I × F) := (mix t a z.1,z.2)
  let H (t : I) (x : X) := if hx : x ∈ S then (e (l t (e.symm ⟨x,hx⟩))).val else x
  have hH (t : I) (x : X) (hx : x ∈ S) :
      H t x = (e (l t (e.symm ⟨x,hx⟩))).val := dif_pos hx
  refine ⟨H,hs,?_,?_,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let D := (univ : Set I) ×ˢ S
    have hd : Continuous (fun z : ↥D => z.val) := continuous_subtype_val
    have hm := e.symm.continuous.comp (hd.snd.subtype_mk (fun z => z.property.2))
    have hc := (continuous_mix hd.fst (continuous_const (y := a)) hm.fst).prodMk hm.snd
    apply (continuous_subtype_val.comp (e.continuous.comp hc)).congr
    exact fun z => (hH z.val.1 z.val.2 z.property.2).symm
  · intro t x hx
    rw [hH _ _ hx]
    exact hu (Subtype.property _)
  · intro x hx
    rw [hH _ _ hx]
    exact ⟨(hb _).mpr (mix_start _ _),hu (Subtype.property _)⟩
  · intro x hx
    rw [hH _ _ hx]
    simp only [l,mix_end,Prod.mk.eta,e.apply_symm_apply,id_eq]
  · intro t x hx
    have ha : (e.symm ⟨x,hx.2⟩).1 = a := by
      apply (hb _).mp
      rw [e.apply_symm_apply]
      exact hx.1
    have he : l t (e.symm ⟨x,hx.2⟩) = e.symm ⟨x,hx.2⟩ := by
      apply Prod.ext
      · change mix t a _ = _
        rw [ha,mix_diag]
      rfl
    rw [hH _ _ hx.2,he,e.apply_symm_apply]
    rfl

def face (Y : Type) (a : I) := {z : I × Y | z.1 = a}

theorem face_closed (a : I) : IsClosed (face Y a) :=
  isClosed_eq continuous_fst continuous_const

def ambientSlide [CompactSpace Y] (a : I) : Slide univ univ (face Y a) where
  H s z := (mix s a z.1,z.2)
  compact := isCompact_univ
  continuous := ((continuous_mix continuous_fst continuous_const
    (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)).continuousOn
  stay _ _ _ := mem_univ _
  start _ _ := ⟨mix_start _ _,mem_univ _⟩
  finish := by intro z _; simp [mix_end]
  fixed := by
    intro s z hz
    have h : z.1 = a := hz.1
    apply Prod.ext
    · change mix s a z.1 = z.1
      rw [h,mix_diag]
    rfl

structure Tube (U V : Set (I × Y)) (F : Type) [TopologicalSpace F] where
  exterior : IsClosed U
  thickening : IsClosed V
  cover (x : I × Y) : U ∈ 𝓝 x ∨ V ∈ 𝓝 x
  collar : (I × F) ≃ₜ ↥(U ∩ V)
  bottom (z) : (collar z).val.1 = 0 ↔ z.1 = 0
  top (z) : (collar z).val.1 = 1 ↔ z.1 = 1

namespace Tube

variable [CompactSpace Y] {U V : Set (I × Y)}

def lower (T : Tube U V F) : Cylinder U V (face Y 0) where
  closed := T.exterior
  cover := T.cover
  ambient := ambientSlide 0
  overlap := Slide.ofProduct T.collar 0 T.bottom
    (T.exterior.inter T.thickening).isCompact inter_subset_left

def upper (T : Tube U V F) : Cylinder U V (face Y 1) where
  closed := T.exterior
  cover := T.cover
  ambient := ambientSlide 1
  overlap := Slide.ofProduct T.collar 1 T.top
    (T.exterior.inter T.thickening).isCompact inter_subset_left

end Tube

end Parafree.Pro.Homology.Transport

end

