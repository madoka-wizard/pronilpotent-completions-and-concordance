module

public import Parafree.HmlCircleLabels

/-!
# A filled exterior with meridional circles in the topological category
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised

variable {X α : Type} [TopologicalSpace X] {U V : Set X}

/-- Conditions only on the ambient space, the tubes and their collars.
In the intended application the ambient space is S⁴ and each collar
has the type of a thickened S² × S¹. No group condition is imposed
on the exterior. -/
structure Filled (U V : Set X) (α : Type) where
  caps : Caps X
  exterior : IsClosed U
  tubes : IsClosed V
  cover (x : X) : U ∈ 𝓝 x ∨ V ∈ 𝓝 x
  path : IsPathConnected U
  charts : Charts ↥U
  parts : Parts V α
  closed (i) : IsClosed (parts.part i)
  connected (i) : IsPathConnected (parts.part i)
  localTube (i) : Charts ↥(parts.part i)
  simple (i) : TrivialPi ↥(parts.part i)
  pathRim (i) : IsPathConnected ((parts.cut U).part i)
  localRim (i) : Charts ↥((parts.cut U).part i)
  point (i) : ↥((parts.cut U).part i)
  circle (i) : FundamentalGroup ↥((parts.cut U).part i) (point i) ≃* Multiplicative ℤ
  o : ↥U
  route (i) : Path (incl (show (parts.cut U).part i ⊆ U from inter_subset_right) (point i)) o

namespace Filled

variable (F : Filled U V α)

abbrev rim (i : α) := (F.parts.cut U).part i

theorem sub (i : α) : F.rim i ⊆ U := inter_subset_right

def meridian (i : α) : FundamentalGroup ↥U F.o :=
  based (F.sub i) (F.point i) (F.route i) (generator (F.circle i))

abbrev free := FreeGroup.lift F.meridian

theorem free_of (i : α) : F.free (FreeGroup.of i) = F.meridian i := FreeGroup.lift_apply_of

include F in
theorem primitives : Primitives U V :=
  F.caps.relative F.exterior F.tubes F.cover F.parts F.connected F.localTube F.simple

variable [CompactSpace X] [T2Space X]

include F in
theorem short : Nonempty (Short ↥U) := by
  have := isCompact_iff_compactSpace.mp F.exterior.isCompact
  have := isPathConnected_iff_pathConnectedSpace.mp F.path
  exact F.charts.short

theorem shortRim (i : α) : Nonempty (Short ↥(F.rim i)) := by
  have : CompactSpace ↥(F.rim i) :=
    isCompact_iff_compactSpace.mp ((F.closed i).inter F.exterior).isCompact
  have := isPathConnected_iff_pathConnectedSpace.mp (F.pathRim i)
  exact (F.localRim i).short

theorem fg : Group.FG (FundamentalGroup ↥U F.o) := by
  have := isCompact_iff_compactSpace.mp F.exterior.isCompact
  exact fg_pi F.short.some F.o

theorem kills {G : Type} [Group G] (φ : FundamentalGroup ↥U F.o →* G)
    (he : ∀ i, φ (F.meridian i) = 1) : φ = 1 := by
  obtain ⟨f,hf⟩ := F.short.some.rep F.o φ
  have hs (i : α) : ∃ a, Gauge (F.rim i) f 1 a := by
    obtain ⟨θ,hθ⟩ := (hf.flat.mono (F.sub i)).represents (F.point i)
    have hz : θ = 1 := by
      apply generator_ext (F.circle i)
      have ha := hf.on_based hθ (i := F.sub i) (F.route i) (generator (F.circle i))
      rw [show based _ _ _ (generator (F.circle i)) = F.meridian i from rfl,
        he,inv_one] at ha
      have ht := (inv_mul_eq_iff_eq_mul.mp ha.symm)
      rw [mul_one] at ht
      exact inv_eq_one.mp (mul_right_cancel (ht.trans (one_mul _).symm))
    obtain ⟨a,_,ha⟩ := hθ.zero (F.pathRim i) (F.localRim i) (DFunLike.congr_fun hz)
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := (F.parts.cut U).trivialize hs
  rw [inter_comm] at ha
  have hw := hf.flat.fill F.exterior F.cover ha
  obtain ⟨ψ,hψ⟩ := hw.holonomy F.o.val
  apply MonoidHom.ext
  intro x
  obtain ⟨p,rfl⟩ := cls_surj x
  let r := p.map (valMap U).continuous
  have hr := hψ r
  erw [(F.caps.simple _).elim (cls r) 1,map_one,inv_one] at hr
  have ht := (patch_gauge U f a).travel (continuous_subtype_val.comp p.continuous)
    (fun t => (p t).property) hr
  simp only [Function.comp_apply,p.source,p.target,mul_one,inv_mul_cancel] at ht
  exact inv_eq_one.mp ((hf.value p).unique ht)

theorem normal : Subgroup.normalClosure (range F.meridian) = ⊤ := by
  let N := Subgroup.normalClosure (range F.meridian)
  have he := F.kills (QuotientGroup.mk' N) (fun i =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_range_self i)))
  exact top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun he x)

theorem lifts : Stallings.Lifts (FundamentalGroup ↥U F.o) := by
  intro Q G _ _ q hq hcen φ
  obtain ⟨f,hf⟩ := F.short.some.rep F.o φ
  choose v hv he using fun i => (hf.flat.mono (F.sub i)).cyclic_lift (F.point i)
    (F.pathRim i) (F.localRim i) (F.shortRim i).some (F.circle i) q hq
  obtain ⟨w,hw,ht⟩ := (F.parts.cut U).combine v hv
  have ha : Agree (V ∩ U) f (fun x y => q (w x y)) :=
    (F.parts.cut U).from_parts (fun i => (he i).trans ((ht i).reverse.map q))
  obtain ⟨u,hu,hq',_⟩ := lift_general F.primitives q hq hcen hf.flat hw ha
  obtain ⟨θ,hθ⟩ := hu.represents F.o
  refine ⟨θ,MonoidHom.ext fun x => ?_⟩
  obtain ⟨p,rfl⟩ := cls_surj x
  have hv' := (hθ.map q).value p
  rw [show (fun x y => q (u x y)) = f from funext fun x => funext (hq' x)] at hv'
  exact inv_injective (hv'.unique (hf.value p))

end Filled

end Parafree.Pro.Homology.Transport

end

