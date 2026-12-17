module

public import Parafree.HmlTopSurgery

/-!
# Finite generation by transitions between finitely many charts
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {f : X → X → G}

theorem finite_labels [CompactSpace X] [T2Space X] (hf : Flat univ f) :
    ∃ (a : X → G) (D : Set G), D.Finite ∧ Near univ (fun W =>
      ∀ x ∈ W, ∀ y ∈ W, a x * f x y * (a y)⁻¹ ∈ Subgroup.closure D) := by
  classical
  choose O hO ho using fun x => hf.local_law x (mem_univ _)
  simp only [nhdsWithin_univ] at hO
  choose K hK hk hc using fun x => exists_mem_nhds_isClosed_subset
    (mem_interior_iff_mem_nhds.mp (show x ∈ interior (interior (O x)) from by
      rw [interior_interior]; exact mem_interior_iff_mem_nhds.mpr (hO x)))
  obtain ⟨u,hu⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hK x)⟩)
  choose r hr hr' using fun x => mem_iUnion₂.mp (hu (mem_univ x))
  have hrk (x : X) : x ∈ K (r x) := interior_subset (hr' x)
  let L (x i : X) := if x ∈ K i then O i else (K i)ᶜ
  have hl (x i : X) : L x i ∈ 𝓝 x := by
    unfold L
    split
    · next hx =>
      exact mem_interior_iff_mem_nhds.mp (hc i hx)
    · next hx => exact (hk i).isOpen_compl.mem_nhds hx
  let W (x : X) := ⋂ i ∈ u, L x i
  have hw (x) : W x ∈ 𝓝 x := (biInter_mem (s := L x) u.finite_toSet).mpr fun i _ => hl x i
  have sub (x y : X) (hy : y ∈ W x) : W x ⊆ O (r y) := by
    have ht : W x ⊆ L x (r y) := fun _ ha => mem_iInter₂.mp ha _ (hr y)
    unfold L at ht
    split at ht
    · exact ht
    exact (ht hy (hrk y)).elim
  obtain ⟨v,hv⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (W x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hw x)⟩)
  let D := image2 f (↑u : Set X) (↑v : Set X)
  let a (x : X) := f (r x) x
  refine ⟨a,D,u.finite_toSet.image2 _ v.finite_toSet,?_⟩
  intro t _
  obtain ⟨b,hb,ht⟩ := mem_iUnion₂.mp (hv (mem_univ t))
  refine ⟨W b,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht),?_⟩
  intro x hx y hy
  have hm (w : X) : f (r w) b ∈ Subgroup.closure D :=
    Subgroup.subset_closure ⟨r w,hr w,b,hb,rfl⟩
  have he (z : X) (hz : z ∈ W b) (l : X) (hl : l ∈ W b) :
      a z * f z l = f (r z) l :=
    ho _ _ (mem_of_mem_nhds (hO _)) _ (sub b z hz hz) _ (sub b z hz hl)
  have hb' := mem_of_mem_nhds (hw b)
  have hy' : f (r x) y * f y b = f (r x) b :=
    ho _ _ (mem_of_mem_nhds (hO _)) _ (sub b x hx hy) _ (sub b x hx hb')
  rw [he x hx y hy,← mul_inv_cancel_right (f (r x) y) (f y b),hy',mul_assoc,← mul_inv_rev,
    he y hy b hb']
  exact (Subgroup.closure D).mul_mem (hm x) ((Subgroup.closure D).inv_mem (hm y))

theorem Travels.in_group {a : X → G} {H : Subgroup G}
    (h : Near univ (fun W => ∀ x ∈ W, ∀ y ∈ W, a x * f x y * (a y)⁻¹ ∈ H))
    {p : I → X} {g : G} (ht : Travels f p g) (hp : Continuous p) :
    a (p 0) * g * (a (p 1))⁻¹ ∈ H := by
  obtain ⟨b,hb,rfl⟩ := ht
  let q (x : I) := a (p 0) * ((b 0)⁻¹ * b x) * (a (p x))⁻¹
  let P := {x | q x ∈ H}
  have he (x : I) : ∃ O ∈ 𝓝 x, ∀ y ∈ O, y ∈ P ↔ x ∈ P := by
    obtain ⟨O,hO,ho⟩ := hb x
    obtain ⟨V,hV,hv⟩ := h (p x) (mem_univ _)
    rw [nhdsWithin_univ] at hV
    refine ⟨O ∩ p ⁻¹' V,inter_mem hO (hp.continuousAt hV),?_⟩
    intro y hy
    change q y ∈ H ↔ q x ∈ H
    have e : q x * (a (p x) * f (p x) (p y) * (a (p y))⁻¹) = q y := by
      simp only [q,mul_assoc,inv_mul_cancel_left,← ho x (mem_of_mem_nhds hO) y hy.1]
    rw [← e,H.mul_mem_cancel_right (hv _ (mem_of_mem_nhds hV) _ hy.2)]
  have hc : IsClopen P := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx => by
        obtain ⟨O,hO,ho⟩ := he x
        exact mem_of_superset hO fun y hy => fun hh => hx ((ho y hy).mp hh)
    · exact isOpen_iff_mem_nhds.mpr fun x hx => by
        obtain ⟨O,hO,ho⟩ := he x
        exact mem_of_superset hO fun y hy => (ho y hy).mpr hx
  have h₀ : (0 : I) ∈ P := by simp [P,q]
  change (1 : I) ∈ P
  rw [hc.eq_univ ⟨_,h₀⟩]
  exact mem_univ _

theorem fg_pi [CompactSpace X] [T2Space X] (s : Short X) (o : X) :
    Group.FG (FundamentalGroup X o) := by
  obtain ⟨a,D,hD,he⟩ := finite_labels (s.flat o)
  refine Group.fg_iff.mpr ⟨D,top_unique ?_,hD⟩
  intro g _
  obtain ⟨p,hp⟩ := cls_surj (((a o)⁻¹ * g * a o)⁻¹)
  have h := (s.travels o p).in_group he p.continuous
  rw [p.source,p.target,hp,inv_inv,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right] at h
  exact h

end Parafree.Pro.Homology.Transport

end

