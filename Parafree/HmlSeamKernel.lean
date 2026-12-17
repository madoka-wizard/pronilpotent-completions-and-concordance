module

public import Parafree.HmlHandleGluing

/-!
# The fundamental group of the quotient in the original collar coordinates
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Pieces

variable {G H K : Type} [Group G] [Group H] [Group K]

theorem KillsExactly.precompose {f : H →* K} {S : Set H} (h : KillsExactly f S)
    (e : G ≃* H) : KillsExactly (f.comp e.toMonoidHom) (e.symm '' S) := by
  refine ⟨h.onto.comp e.surjective,?_⟩
  have he : (f.comp e.toMonoidHom).ker = Subgroup.map e.symm.toMonoidHom f.ker := by
    erw [Subgroup.map_equiv_eq_comap_symm e.symm]
    rfl
  rw [he,h.ker,Subgroup.map_normalClosure _ _ e.symm.surjective]
  rfl

namespace Seam

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (d : Seam A B C)

def enter : C(A,d.Space) := ⟨d.left,d.emb_left.continuous⟩
def seamMap : C(C,A) := ⟨d.a,d.ha.continuous⟩

variable [CompactSpace A] [CompactSpace B] [CompactSpace C] [T2Space A] [T2Space B]

omit [CompactSpace A] [CompactSpace B] in
theorem on_overlap (o : C) :
    range (i (d.join o)) =
      (FundamentalGroup.map (cmap d.lhomeo) (d.a o)) '' range (FundamentalGroup.map d.seamMap o) := by
  have he (g : FundamentalGroup C o) :
      i (d.join o) (FundamentalGroup.map (cmap d.joined) o g) =
        FundamentalGroup.map (cmap d.lhomeo) (d.a o) (FundamentalGroup.map d.seamMap o g) := by
    obtain ⟨p,rfl⟩ := cls_surj g
    rfl
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨u,rfl⟩ := (homeo_pi d.joined o).2 g
    exact ⟨_,mem_range_self u,(he u).symm⟩
  rintro ⟨_,⟨g,rfl⟩,rfl⟩
  exact ⟨_,he g⟩

theorem attach (o : C) (h : Pieces d.L d.R) (hb : TrivialPi B) :
    KillsExactly (FundamentalGroup.map d.enter (d.a o)) (range (FundamentalGroup.map d.seamMap o)) := by
  have := d.hausdorff
  let w := d.join o
  have hs : TrivialPi ↥d.R := fun x => ⟨fun _ _ =>
    (homeo_pi d.rhomeo.symm x).1 ((hb _).elim _ _)⟩
  have hk : Function.Surjective (k w) := fun _ => ⟨1,(hs _).elim _ _⟩
  obtain ⟨h₁,h₂⟩ := h.attach w hk
  have hh : ((k w).ker : Set _) = univ := eq_univ_of_forall fun g =>
    show k w g = 1 from (hs _).elim _ _
  rw [hh,image_univ] at h₂
  let e := MulEquiv.ofBijective _ (homeo_pi d.lhomeo (d.a o))
  have t : KillsExactly (j w) (range (i w)) := ⟨h₁,h₂⟩
  have ht := t.precompose e
  have he : range (i w) = e '' range (FundamentalGroup.map d.seamMap o) := d.on_overlap o
  erw [he,image_image,show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at ht
  have hmap : (j w).comp e.toMonoidHom = FundamentalGroup.map d.enter (d.a o) := by
    apply MonoidHom.ext
    intro g
    obtain ⟨p,rfl⟩ := cls_surj g
    rfl
  erw [hmap] at ht
  exact ht

end Seam

end Parafree.Pro.Homology.Transport

end

