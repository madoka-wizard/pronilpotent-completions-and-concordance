module

public import Parafree.HmlFullCylinder

/-!
# Realizing compatible homomorphisms on a two-piece cover
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {U V S : Set X}
    {f g : X → X → G} {a : X → G}

theorem Gauge.flat (hf : Flat S f) (h : Gauge S f g a) (hd : ∀ x, g x x = 1) :
    Flat S g := by
  refine ⟨hd,fun x hx => ?_⟩
  obtain ⟨O,hO,ho⟩ := hf.local_law _ hx
  obtain ⟨W,hW,hw⟩ := h _ hx
  refine ⟨O ∩ W,inter_mem hO hW,?_⟩
  intro r hr s hs t ht
  apply mul_right_cancel (b := a t)
  rw [mul_assoc,← hw _ hs.2 _ ht.2,← mul_assoc,← hw _ hr.2 _ hs.2,mul_assoc,
    ho _ hr.1 _ hs.1 _ ht.1,hw _ hr.2 _ ht.2]

theorem Gauge.paste (hu : IsClosed U) (h : Gauge (U ∩ V) f g a) (hf : Flat U f)
    (hg : Flat V g) (hc : ∀ x, U ∈ 𝓝 x ∨ V ∈ 𝓝 x) :
    ∃ w, Flat univ w ∧ Gauge U f w a ∧ Gauge V g w 1 := by
  classical
  let w (x y : X) := if x ∈ U ∧ y ∈ U then a x * f x y * (a y)⁻¹ else g x y
  have hd (x : X) : w x x = 1 := by simp [w,hf.diag,hg.diag]
  have h₁ : Gauge U f w a := by
    intro x _
    refine ⟨U,self_mem_nhdsWithin,?_⟩
    intro y hy z hz
    unfold w
    rw [if_pos ⟨hy,hz⟩,inv_mul_cancel_right]
  have h₂ : Gauge V g w 1 := by
    intro x hx
    by_cases he : x ∈ U
    · obtain ⟨W,hW,hw⟩ := h x ⟨he,hx⟩
      obtain ⟨O,hO,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
      refine ⟨O ∩ V,inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,?_⟩
      intro y hy z hz
      simp only [Pi.one_apply,one_mul,mul_one,w]
      split
      · next h' =>
        rw [hw _ (ho ⟨hy.1,h'.1,hy.2⟩) _ (ho ⟨hz.1,h'.2,hz.2⟩),mul_inv_cancel_right]
      rfl
    refine ⟨Uᶜ,mem_nhdsWithin_of_mem_nhds (hu.isOpen_compl.mem_nhds he),?_⟩
    intro y hy z _
    simp only [Pi.one_apply,one_mul,mul_one,w,if_neg (show ¬(y ∈ U ∧ z ∈ U) from fun h => hy h.1)]
  exact ⟨w,⟨hd,Near.glue hc (h₁.flat hf hd).local_law (h₂.flat hg hd).local_law⟩,h₁,h₂⟩

def valMap (S : Set X) : C(↥S,X) := ⟨Subtype.val,continuous_subtype_val⟩

theorem Represents.matching {o : S} {φ ψ : FundamentalGroup ↥S o →* G}
    (hf : Represents S o φ f) (hg : Represents S o ψ g) (he : φ = ψ)
    (hs : IsPathConnected S) (l : Charts ↥S) : ∃ a : X → G, a o.val = 1 ∧ Gauge S f g a := by
  subst ψ
  apply hf.flat.compare hg.flat hs l o
  intro p
  exact ((hf.flat.restrict.follows _).unique (hf.value p)).trans
    ((hg.flat.restrict.follows _).unique (hg.value p)).symm

theorem Represents.respects {o : S} {φ : FundamentalGroup ↥S o →* G}
    {ψ : FundamentalGroup X o.val →* G}
    (hf : Represents S o φ f) (h : Gauge S f g a) (ha : a o.val = 1)
    (hg : ∀ p : Path o.val o.val, Travels g p (ψ (cls p))⁻¹) :
    ψ.comp (FundamentalGroup.map (valMap S) o) = φ := by
  refine MonoidHom.ext fun w => ?_
  obtain ⟨p,rfl⟩ := cls_surj w
  have ht := h.travel (continuous_subtype_val.comp p.continuous) (fun t => (p t).property)
    (hg (p.map (valMap S).continuous))
  simp only [Function.comp_apply,p.source,p.target,ha,inv_one,one_mul,mul_one] at ht
  exact inv_injective (ht.unique (hf.value p))

/-- A two-piece cover of a compact space. The intersection is taken
before passing to the interiors, allowing for thick collars. -/
structure Pieces (U V : Set X) : Prop where
  left : IsClosed U
  right : IsClosed V
  cover (x : X) : U ∈ 𝓝 x ∨ V ∈ 𝓝 x
  pathU : IsPathConnected U
  pathV : IsPathConnected V
  pathW : IsPathConnected (U ∩ V)
  chartU : Charts ↥U
  chartV : Charts ↥V
  chartW : Charts ↥(U ∩ V)
  chartX : Charts X

namespace Pieces

variable (o : ↥(U ∩ V))

abbrev u (o : ↥(U ∩ V)) : ↥U := inclusion inter_subset_left o
abbrev v (o : ↥(U ∩ V)) : ↥V := inclusion inter_subset_right o

abbrev i := FundamentalGroup.map (incl (show U ∩ V ⊆ U from inter_subset_left)) o
abbrev k := FundamentalGroup.map (incl (show U ∩ V ⊆ V from inter_subset_right)) o
abbrev j := FundamentalGroup.map (valMap U) (u o)
abbrev r := FundamentalGroup.map (valMap V) (v o)

theorem square : (j o).comp (i o) = (r o).comp (k o) := by
  refine MonoidHom.ext fun b => ?_
  obtain ⟨p,rfl⟩ := cls_surj b
  rfl

variable [CompactSpace X] [T2Space X]

theorem push (h : Pieces U V)
    (φ : FundamentalGroup ↥U (u o) →* G) (ψ : FundamentalGroup ↥V (v o) →* G)
    (he : φ.comp (i o) = ψ.comp (k o)) :
    ∃ ρ : FundamentalGroup X o.val →* G, ρ.comp (j o) = φ ∧ ρ.comp (r o) = ψ := by
  have : CompactSpace ↥U := isCompact_iff_compactSpace.mp h.left.isCompact
  have : CompactSpace ↥V := isCompact_iff_compactSpace.mp h.right.isCompact
  have : PathConnectedSpace ↥U := isPathConnected_iff_pathConnectedSpace.mp h.pathU
  have : PathConnectedSpace ↥V := isPathConnected_iff_pathConnectedSpace.mp h.pathV
  obtain ⟨s⟩ := h.chartU.short
  obtain ⟨t⟩ := h.chartV.short
  obtain ⟨_,hf⟩ := s.rep (u o) φ
  obtain ⟨_,hg⟩ := t.rep (v o) ψ
  obtain ⟨a,ha,hm⟩ := (hf.sub (o := o) (j := inter_subset_left)).matching
    (hg.sub (o := o) (j := inter_subset_right)) he h.pathW h.chartW
  obtain ⟨w,hw,h₁,h₂⟩ := hm.paste h.left hf.flat hg.flat h.cover
  obtain ⟨ρ,hρ⟩ := hw.holonomy o.val
  exact ⟨ρ,hf.respects h₁ ha hρ,hg.respects h₂ rfl hρ⟩

end Pieces

end Parafree.Pro.Homology.Transport

end

