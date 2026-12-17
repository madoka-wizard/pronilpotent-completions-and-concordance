module

public import Parafree.HmlHandleDimension

/-!
# Naturality of the surgery maps under basing paths from a fixed space
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {X Y K A T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    [TopologicalSpace A] [TopologicalSpace T]

abbrev shift {x y : X} (r : Path x y) := FundamentalGroup.fundamentalGroupMulEquivOfPath r

open Path.Homotopic.Quotient in
theorem shift_loop {x y : X} (r : Path x y) (p : Path x x) :
    shift r (cls p) = cls (r.symm.trans (p.trans r)) := by
  unfold cls
  rw [mk_trans,mk_symm,mk_trans]
  rfl

theorem natural {x y : X} (a : C(X,Y)) (r : Path x y) (g : FundamentalGroup X x) :
    shift (r.map a.continuous) (FundamentalGroup.map a x g) =
      FundamentalGroup.map a y (shift r g) := by
  obtain ⟨p,rfl⟩ := cls_surj g
  change shift _ (cls (p.map a.continuous)) = _
  rw [shift_loop,shift_loop]
  change _ = cls ((r.symm.trans (p.trans r)).map a.continuous)
  rw [Path.map_trans,Path.map_trans,Path.map_symm]

def loopClass (c : C(T,K)) (x : T) (g : FundamentalGroup T x) {o : K}
    (r : Path (c x) o) : FundamentalGroup K o :=
  shift r (FundamentalGroup.map c x g)

theorem based_step (a : C(A,X)) (d : C(A,Y)) (p : C(T,A))
    (x : T) (g : FundamentalGroup T x)
    (h : ∃ φ : FundamentalGroup X (a (p x)) →* FundamentalGroup Y (d (p x)),
      KillsExactly φ {FundamentalGroup.map (a.comp p) x g} ∧
        φ.comp (FundamentalGroup.map a (p x)) = FundamentalGroup.map d (p x))
    (b : C(K,A)) (c : C(T,K)) (he : b.comp c = p) {o : K} (r : Path (c x) o) :
    ∃ φ : FundamentalGroup X (a (b o)) →* FundamentalGroup Y (d (b o)),
      KillsExactly φ {FundamentalGroup.map (a.comp b) o (loopClass c x g r)} ∧
        φ.comp (FundamentalGroup.map (a.comp b) o) = FundamentalGroup.map (d.comp b) o := by
  subst p
  obtain ⟨φ,hφ,hb⟩ := h
  let i := shift (r.map (a.comp b).continuous)
  let j := shift (r.map (d.comp b).continuous)
  refine ⟨j.toMonoidHom.comp (φ.comp i.symm.toMonoidHom),?_,?_⟩
  · have ht := (hφ.precompose i.symm).after (g := j.toMonoidHom) j.bijective
    have hi : i (FundamentalGroup.map (a.comp (b.comp c)) x g) =
        FundamentalGroup.map (a.comp b) o (loopClass c x g r) := by
      unfold loopClass
      rw [← natural]
      obtain ⟨q,rfl⟩ := cls_surj g
      rfl
    erw [image_singleton,hi] at ht
    exact ht
  apply MonoidHom.ext
  intro v
  obtain ⟨u,rfl⟩ := (shift r).surjective v
  change j (φ (i.symm (FundamentalGroup.map (a.comp b) o (shift r u)))) =
    FundamentalGroup.map (d.comp b) o (shift r u)
  rw [← natural,← natural]
  have hi := i.symm_apply_apply (FundamentalGroup.map (a.comp b) (c x) u)
  change j (φ (i.symm (i _))) = j _
  rw [hi]
  apply congrArg j
  have ht := DFunLike.congr_fun hb (FundamentalGroup.map b (c x) u)
  obtain ⟨q,rfl⟩ := cls_surj u
  exact ht

end Handle

end Parafree.Pro.Homology.Transport

end

