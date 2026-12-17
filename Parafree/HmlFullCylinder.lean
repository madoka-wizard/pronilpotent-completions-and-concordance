module

public import Parafree.HmlGlueFlat

/-!
# Normal generation and all lower central isomorphisms for cylinders
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {U V B S : Set X}
    {f g k : X → X → G} {a b : X → G}

theorem Gauge.comp (h : Gauge S f g a) (h' : Gauge S g k b) :
    Gauge S f k (fun x => b x * a x) := by
  intro x hx
  obtain ⟨W,hW,hw⟩ := h _ hx
  obtain ⟨O,hO,ho⟩ := h' _ hx
  refine ⟨W ∩ O,inter_mem hW hO,?_⟩
  intro y hy z hz
  rw [mul_assoc,hw _ hy.1 _ hz.1,← mul_assoc,ho _ hy.2 _ hz.2,mul_assoc]

theorem Cylinder.trivialize (h : Cylinder U V B) (hf : Flat U f)
    (ha : Gauge (B ∩ U) f 1 a) : ∃ c, Gauge U f 1 c := by
  classical
  obtain ⟨b,hb,hb'⟩ := h.overlap.move hf ha
  let d (x : X) := if x ∈ B then a x else b x
  have hd : Gauge (B ∩ U) f 1 d := ha.change fun _ hx => (if_pos hx.1).symm
  have hd' : Gauge (U ∩ V) f 1 d := by
    apply hb'.change
    intro x hx
    unfold d
    split
    · next hg => exact hb ⟨hg,hx⟩
    rfl
  have hP := hf.fill h.closed h.cover hd'
  have hp : Gauge (B ∩ univ) (patch U f d) 1 1 := by
    rw [inter_univ]
    have hh := patch_trivial h.closed (V := B) (by rw [inter_comm]; exact hd)
    intro x hx
    obtain ⟨O,hO,ho⟩ := hh x hx
    refine ⟨O,hO,?_⟩
    intro y hy z hz
    simp only [ho _ hy _ hz,Pi.one_apply]
  obtain ⟨m,_,hm⟩ := h.ambient.move hP hp
  exact ⟨_,(patch_gauge U f d).comp (Near.mono hm (subset_univ _))⟩

/-- A flat representative with a specified based holonomy. -/
structure Represents (S : Set X) (o : S) (φ : FundamentalGroup ↥S o →* G)
    (f : X → X → G) : Prop where
  flat : Flat S f
  value (p : Path o o) : Travels f (fun t => (p t).val) (φ (cls p))⁻¹

theorem Short.rep (s : Short ↥S) (o : S) (φ : FundamentalGroup ↥S o →* G) :
    ∃ f : X → X → G, Represents S o φ f := by
  let u (x y : S) := φ (s.universal o x y)
  refine ⟨ambient S u,ambient_flat ((s.flat o).map φ),?_⟩
  intro p
  have he : u = fun x y : S => ambient S u x.val y.val :=
    funext fun x => funext fun y => (ambient_val u x y).symm
  have hv : Travels u p (φ ((cls p)⁻¹)) := (s.travels o p).map φ
  rw [map_inv,he] at hv
  exact hv

theorem Represents.kill {o : U} {φ : FundamentalGroup ↥U o →* G}
    (h : Represents U o φ f) (ha : Gauge U f 1 a) : φ = 1 := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨p,rfl⟩ := cls_surj g
  have he := ha.loop (continuous_subtype_val.comp p.continuous) (fun t => (p t).property)
    (congrArg Subtype.val (p.source.trans p.target.symm))
  exact inv_eq_one.mp ((h.value p).unique he)

theorem Represents.sub {o : S} {j : S ⊆ U}
    {φ : FundamentalGroup ↥U (incl j o) →* G} (h : Represents U (incl j o) φ f) :
    Represents S o (φ.comp (FundamentalGroup.map (incl j) o)) f :=
  ⟨h.flat.mono j,fun p => h.value (p.map (incl j).continuous)⟩

theorem Represents.zero {o : S} {φ : FundamentalGroup ↥S o →* G} (h : Represents S o φ f)
    (hs : IsPathConnected S) (l : Charts ↥S) (he : ∀ x, φ x = 1) :
    ∃ a : X → G, a o.val = 1 ∧ Gauge S f 1 a := by
  apply h.flat.compare (Flat.one S) hs l o
  intro p
  rw [Flat.constant]
  have hh := h.value p
  rw [he,inv_one] at hh
  exact (h.flat.restrict.follows _).unique hh

theorem Cylinder.kills (h : Cylinder U V B) (o : ↥(B ∩ U)) (s : Short ↥U)
    (hs : IsPathConnected (B ∩ U)) (l : Charts ↥(B ∩ U))
    (φ : FundamentalGroup ↥U (endMap B U o) →* G)
    (he : ∀ a, φ (FundamentalGroup.map (endMap B U) o a) = 1) : φ = 1 := by
  obtain ⟨_,hf⟩ := s.rep (endMap B U o) φ
  obtain ⟨_,_,ha⟩ := (hf.sub (o := o) (j := inter_subset_right)).zero hs l he
  obtain ⟨_,hb⟩ := h.trivialize hf.flat ha
  exact hf.kill hb

theorem Cylinder.normal (h : Cylinder U V B) (o : ↥(B ∩ U)) (s : Short ↥U)
    (hs : IsPathConnected (B ∩ U)) (l : Charts ↥(B ∩ U)) :
    Subgroup.normalClosure (range (FundamentalGroup.map (endMap B U) o)) = ⊤ := by
  let j := FundamentalGroup.map (endMap B U) o
  let N := Subgroup.normalClosure (range j)
  have he := h.kills o s hs l (QuotientGroup.mk' N)
    (fun a => (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_range_self a)))
  exact top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun he x)

theorem Cylinder.stages (h : Cylinder U V B) (o : ↥(B ∩ U)) (s : Short ↥U)
    (hs : IsPathConnected (B ∩ U)) (l : Charts ↥(B ∩ U)) (r : Short ↥(B ∩ U)) :
    Orr.Stages (FundamentalGroup.map (endMap B U) o) := by
  let j := FundamentalGroup.map (endMap B U) o
  have hj : Acyclic.Full j := by
    let a := Abelianization.of.comp j
    let k := (QuotientGroup.mk' a.range).comp Abelianization.of
    have he := h.kills o s hs l k
      (fun x => (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩)
    exact fun x => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun he x)
  intro n
  obtain ⟨t,ht⟩ := h.extend_pi o r n
  have hh : (onStage j n).comp t = quot _ n := hj.nil_ext
    (fun a => by rw [MonoidHom.comp_apply,show t (j a) = _ from DFunLike.congr_fun ht a,onStage_quot])
    (nil_stage _ _)
  refine ⟨h.stage_injective o r n,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral _ n) y
  exact ⟨t x,DFunLike.congr_fun hh x⟩

end Parafree.Pro.Homology.Transport

end

