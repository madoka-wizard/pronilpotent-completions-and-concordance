module

public import Parafree.HmlHull
public import Parafree.HmlLinkImage
import Lean.Elab.Tactic.Omega

/-!
# Universal closures inside the completion via subgroups of a product
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic
open LocalStages

variable {G B : Type} [Group G] [Group B] {m : ℕ} {t : Theory}

theorem inherited_genus (h : Genus G m) {j : G →* B} (hj : Full j)
    {e : B →* Completion G} (he : ∀ a, e (j a) = unit G a) :
    Genus B m ∧ e.ker = residual B := by
  have hs : Orr.Stages j := hj.quotients e he
  refine ⟨fun n => ?_,?_⟩
  · obtain ⟨v⟩ := h n
    exact ⟨(Orr.inverse hs n).trans v⟩
  · have hu : e = Orr.linkMap hs := by
      apply MonoidHom.ext
      intro x
      apply coord_ext
      intro n
      have hh : (proj G n).comp e = (proj G n).comp (Orr.linkMap hs) :=
        hj.nil_ext (fun a => congrArg (proj G n) ((he a).trans (Orr.link_meridian hs a).symm))
          (nil_stage _ _)
      exact DFunLike.congr_fun hh x
    rw [hu]
    exact Orr.link_kernel hs

theorem stage_separated (h : Genus G m) (ac : Closed t B)
    {j : G →* B} {e : B →* Completion G} (he : ∀ a, e (j a) = unit G a)
    {H : Subgroup B} (k : LocalStages.Good j H) :
    IsParafree H m ∧ Function.Injective (e.comp H.subtype) := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr k.fg
  obtain ⟨hg,hk⟩ := inherited_genus h k.full (e := e.comp H.subtype) he
  have hs : residual H = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    apply H.subtype_injective
    rw [map_one]
    exact Closed.kills ac hg.finite_normal H.subtype hg.perfect.ge hx
  exact ⟨⟨hs,hg⟩,((e.comp H.subtype).ker_eq_bot_iff).mp (hk.trans hs)⟩

theorem family_injective [Group.FG G] (h : Genus G m) (ac : Closed t B)
    {j : G →* B} {e : B →* Completion G} (he : ∀ a, e (j a) = unit G a) :
    Function.Injective (e.comp (family j).subtype) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  obtain ⟨H,k,hx'⟩ := x.property
  have h1 : (⟨x.val,hx'⟩ : H) = 1 := (stage_separated h ac he k).2
    ((show e x.val = 1 from hx).trans (map_one (e.comp H.subtype)).symm)
  exact Subtype.ext (congrArg H.subtype h1)

abbrev model (t : Theory) (G : Type) [Group G] := hull t (unit G)
abbrev canonical (t : Theory) (G : Type) [Group G] := hullUnit t (unit G)

/-- Take homologically generated stages in the product. Projection onto
the first coordinate is injective, so these stages are graphs. -/
theorem graph_extension [Group.FG G] (h : Genus G m) (ac : Closed t B) (f : G →* B) :
    ∃ g : model t G →* B, g.comp (canonical t G) = f := by
  let j := (unit G).prod f
  let e := MonoidHom.fst (Completion G) B
  let r := MonoidHom.snd (Completion G) B
  let L := family j
  let p := e.comp L.subtype
  have hp : Function.Injective p :=
    family_injective (j := j) (e := e) h (closed_prod (closed_completion t G) ac) (fun _ => rfl)
  have hc : Closed t L := Stable.closed (stages_stable j)
    (closed_prod (closed_completion t G) ac)
  have hL : model t G ≤ p.range :=
    hull_le (fun a => ⟨LocalStages.inclusion j a,rfl⟩)
      (stable_range (closed_completion t G) hc p)
  let v : L ≃* p.range := MulEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ hxy => hp (congrArg Subtype.val hxy),p.rangeRestrict_surjective⟩
  let u := v.symm.toMonoidHom.comp (Subgroup.inclusion hL)
  refine ⟨(r.comp L.subtype).comp u,MonoidHom.ext fun a => ?_⟩
  have he : u (canonical t G a) = LocalStages.inclusion j a :=
    v.symm_apply_apply (LocalStages.inclusion j a)
  exact congrArg (r.comp L.subtype) he

theorem closure_exists [Group.FG G] (h : Genus G m) (t : Theory) :
    Universal t (canonical t G) := by
  refine ⟨Stable.closed (hull_stable t _) (closed_completion t G),fun B _ ac f => ?_⟩
  obtain ⟨g,hg⟩ := graph_extension h ac f
  exact ⟨g,hg,fun u hu => hull_ext ac (hu.trans hg.symm)⟩

end Parafree.Pro.Homology.Revised
