module

public import Parafree.HmlAttachmentSurjection

/-!
# Local multiplication laws carried by an embedded piece and pulled back by a deformation
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


variable {Y X G : Type} [TopologicalSpace Y] [TopologicalSpace X] [Group G]

theorem local_pull {f : Y → Y → G} {e : X → Y} (he : IsEmbedding e)
    (h : Flat univ (fun x y => f (e x) (e y))) (b : C(Y,Y)) {x : Y} {O : Set Y}
    (ho : O ∈ 𝓝 x) (hb : MapsTo b O (range e)) :
    ∃ U ∈ 𝓝 x, Law (fun u v => f (b u) (b v)) U := by
  obtain ⟨a,ha⟩ := hb (mem_of_mem_nhds ho)
  obtain ⟨W,hW,hw⟩ := h.local_law a (mem_univ _)
  rw [nhdsWithin_univ,he.isInducing.nhds_eq_comap,ha] at hW
  obtain ⟨Z,hZ,hz⟩ := mem_comap.mp hW
  let U := O ∩ b ⁻¹' Z
  have ht (y : Y) (hy : y ∈ U) : ∃ t ∈ W, b y = e t := by
    obtain ⟨t,he'⟩ := hb hy.1
    exact ⟨t,hz (show e t ∈ Z from he'.symm ▸ hy.2),he'.symm⟩
  refine ⟨U,inter_mem ho (b.continuous.continuousAt.preimage_mem_nhds hZ),?_⟩
  intro u hu v hv w h'
  obtain ⟨a,ha,hu'⟩ := ht _ hu
  obtain ⟨c,hc,hv'⟩ := ht _ hv
  obtain ⟨d,hd,hw'⟩ := ht _ h'
  change f (b u) (b v) * f (b v) (b w) = f (b u) (b w)
  rw [hu',hv',hw']
  exact hw _ ha _ hc _ hd

theorem same_law {f g : X → X → G} (hf : Flat univ f) (h : Agree univ f g) :
    Flat univ g := by
  constructor
  · intro x
    obtain ⟨O,hO,he⟩ := h x (mem_univ _)
    rw [nhdsWithin_univ] at hO
    have hm := mem_of_mem_nhds hO
    exact (he x hm x hm).symm.trans (hf.diag x)
  intro x hx
  obtain ⟨O,hO,he⟩ := h x hx
  obtain ⟨W,hW,hw⟩ := hf.local_law x hx
  refine ⟨O ∩ W,inter_mem hO hW,?_⟩
  intro a ha b hb c hc
  rw [← he a ha.1 b hb.1,← he b hb.1 c hc.1,← he a ha.1 c hc.1]
  exact hw _ ha.2 _ hb.2 _ hc.2

theorem adjust {f g : X → X → G} {a : X → G} (h : Gauge univ g f a)
    (hg : Flat univ g) : ∃ k, Flat univ k ∧ Agree univ k f := by
  let k (x y : X) := a x * g x y * (a y)⁻¹
  have ht : Gauge univ g k a := by
    intro x _
    exact ⟨univ,univ_mem,fun y _ z _ => by simp only [k,inv_mul_cancel_right]⟩
  refine ⟨k,ht.flat hg (fun x => by simp [k,hg.diag]),?_⟩
  intro x hx
  obtain ⟨V,hV,hv⟩ := h _ hx
  exact ⟨V,hV,fun y hy z hz => by unfold k; rw [hv _ hy _ hz,mul_inv_cancel_right]⟩

end Slicing

end Parafree.Pro.Homology.Transport

end

