module

public import Parafree.HmlRoundLink

/-!
# Open tubular charts on the ends of a concordance
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Framing

variable {Y S N : Type} [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace N]
    {m : ℕ} (f : Framing (Fin m) (I × S) N (I × Y))

def EndAt (a : I) : Prop :=
  ∀ i z t s, (f.e i (z,t,s)).1 = a ↔ t = a

def sectionMap (a : I) (i : Fin m) (x : N × S) : Y :=
  (f.e i (x.1,a,x.2)).2

variable {f} {a : I} (ha : f.EndAt a)

include ha in
theorem EndAt.image (i : Fin m) (x : N × S) :
    f.e i (x.1,a,x.2) = (a,f.sectionMap a i x) :=
  Prod.ext ((ha i _ _ _).mpr rfl) rfl

include ha in
theorem EndAt.open_chart (i : Fin m) : IsOpenEmbedding (f.sectionMap a i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact ((f.chart i).continuous.comp (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).snd
  · intro x y h
    have he := (ha.image i x).trans ((congrArg (Prod.mk a) h).trans (ha.image i y).symm)
    exact congrArg (fun z : N × I × S => (z.1,z.2.2)) ((f.chart i).injective he)
  intro O hO
  let q (z : N × I × S) := (z.1,z.2.2)
  have he : f.sectionMap a i '' O = (Prod.mk a) ⁻¹' (f.e i '' (q ⁻¹' O)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(x.1,a,x.2),hx,ha.image i x⟩
    rintro ⟨⟨z,t,s⟩,hz,hw⟩
    obtain rfl := (ha i z t s).mp (congrArg Prod.fst hw)
    exact ⟨(z,s),hz,congrArg Prod.snd hw⟩
  rw [he]
  exact ((f.chart i).isOpenMap _ (hO.preimage
    (continuous_fst.prodMk continuous_snd.snd))).preimage (continuous_const.prodMk continuous_id)

def EndAt.frame (ha : f.EndAt a) : Framing (Fin m) S N Y where
  e := f.sectionMap a
  chart := ha.open_chart
  separate := by
    intro i j x y h
    exact f.separate ((ha.image i x).trans ((congrArg (Prod.mk a) h).trans (ha.image j y).symm))

variable (r : Radii N)

theorem EndAt.outside (y : Y) :
    (a,y) ∈ f.outside r ↔ y ∈ ha.frame.outside r := by
  constructor
  · intro h k
    obtain ⟨i,x,hx,h'⟩ := mem_iUnion.mp k
    exact h (mem_iUnion.mpr ⟨i,(x.1,a,x.2),⟨hx.1,mem_univ _⟩,
      (ha.image i x).trans (congrArg (Prod.mk a) h')⟩)
  intro h k
  obtain ⟨i,⟨z,t,s⟩,hz,he⟩ := mem_iUnion.mp k
  obtain rfl := (ha i z t s).mp (congrArg Prod.fst he)
  exact h (mem_iUnion.mpr ⟨i,(z,s),⟨hz.1,mem_univ _⟩,congrArg Prod.snd he⟩)

def EndAt.homeo : ↥(face Y a ∩ f.outside r) ≃ₜ ↥(ha.frame.outside r) where
  toFun w := ⟨w.val.2,(ha.outside r _).mp (by
    rw [show (a,w.val.2) = w.val from Prod.ext (Eq.symm w.property.1) rfl]
    exact w.property.2)⟩
  invFun y := ⟨(a,y.val),rfl,(ha.outside r _).mpr y.property⟩
  left_inv w := Subtype.ext (Prod.ext (Eq.symm w.property.1) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

end Framing

end Parafree.Pro.Homology.Transport

end

