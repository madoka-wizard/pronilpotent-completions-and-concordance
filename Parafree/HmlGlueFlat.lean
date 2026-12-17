module

public import Parafree.HmlGaugeGlue

/-!
# Extending a transport across a piece on which it becomes trivial
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {S U V B : Set X}
    {f g : X → X → G} {a : X → G}

open scoped Classical in
def patch (U : Set X) (f : X → X → G) (a : X → G) (x y : X) :=
  if x ∈ U ∧ y ∈ U then a x * f x y * (a y)⁻¹ else 1

theorem patch_gauge (U : Set X) (f : X → X → G) (a : X → G) :
    Gauge U f (patch U f a) a := by
  intro x _
  refine ⟨U,self_mem_nhdsWithin,?_⟩
  intro y hy z hz
  rw [patch,if_pos ⟨hy,hz⟩,inv_mul_cancel_right]

theorem patch_trivial (hu : IsClosed U) (h : Gauge (U ∩ V) f 1 a) :
    Agree V (patch U f a) 1 := by
  intro x hx
  by_cases he : x ∈ U
  · obtain ⟨W,hW,hw⟩ := h x ⟨he,hx⟩
    obtain ⟨O,hO,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
    refine ⟨O ∩ V,inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,?_⟩
    intro y hy z hz
    unfold patch
    split
    · next h' =>
      rw [hw _ (ho ⟨hy.1,h'.1,hy.2⟩) _ (ho ⟨hz.1,h'.2,hz.2⟩),mul_inv_cancel_right]
    rfl
  refine ⟨Uᶜ,mem_nhdsWithin_of_mem_nhds (hu.isOpen_compl.mem_nhds he),?_⟩
  intro y hy z _
  exact if_neg fun h => hy h.1

theorem Flat.fill (hf : Flat U f) (hu : IsClosed U) (hc : ∀ x, U ∈ 𝓝 x ∨ V ∈ 𝓝 x)
    (h : Gauge (U ∩ V) f 1 a) : Flat univ (patch U f a) := by
  classical
  refine ⟨fun x => by simp [patch,hf.diag],Near.glue hc ?_ ?_⟩
  · intro x hx
    obtain ⟨O,hO,ho⟩ := hf.local_law x hx
    refine ⟨O ∩ U,inter_mem hO self_mem_nhdsWithin,?_⟩
    intro r hr s hs t ht
    simp only [patch,hr.2,hs.2,ht.2,and_self,if_true,mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc (f r s),ho _ hr.1 _ hs.1 _ ht.1]
  intro x hx
  obtain ⟨O,hO,ho⟩ := patch_trivial hu h _ hx
  refine ⟨O,hO,?_⟩
  intro r hr s hs t ht
  rw [ho _ hr _ hs,ho _ hs _ ht,ho _ hr _ ht]
  exact one_mul _

theorem Slide.move (r : Slide S U B) (hf : Flat U f) (h : Gauge (B ∩ U) f 1 a) :
    ∃ b : X → G, EqOn b a (B ∩ S) ∧ Gauge S f 1 b := by
  let P (t : I) := ∃ b : X → G, EqOn b a (B ∩ S) ∧
    Gauge S (fun x y => f (r.H t x) (r.H t y)) 1 b
  have h₀ : P 0 := by
    refine ⟨a ∘ r.H 0,fun x hx => congrArg a (r.fixed 0 hx),?_⟩
    intro x hx
    obtain ⟨O,hO,ho⟩ := h _ (r.start hx)
    have hh : ContinuousOn (r.H 0) S :=
      r.continuous.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hu => ⟨mem_univ _,hu⟩)
    exact ⟨_,(hh x hx).tendsto_nhdsWithin r.start hO,fun _ hy _ hz => ho _ hy _ hz⟩
  have step (t s : I) (hst : Near S (fun O => ∃ Z, Law f Z ∧
      MapsTo (r.H t) O Z ∧ MapsTo (r.H s) O Z)) (ht : P t) : P s := by
    obtain ⟨b,hb,he⟩ := ht
    refine ⟨fun x => b x * f (r.H t x) (r.H s x),?_,?_⟩
    · intro x hx
      simp only [r.fixed t hx,r.fixed s hx,hf.diag,mul_one,hb hx]
    intro x hx
    obtain ⟨O,hO,ho⟩ := he _ hx
    obtain ⟨W,hW,Z,hz,hu,hv⟩ := hst _ hx
    refine ⟨O ∩ W,inter_mem hO hW,?_⟩
    intro y hy z hz'
    have ha := ho y hy.1 z hz'.1
    simp only [Pi.one_apply,one_mul] at ha ⊢
    rw [mul_assoc,hz _ (hu hy.2) _ (hv hy.2) _ (hv hz'.2),
      ← hz _ (hu hy.2) _ (hu hz'.2) _ (hv hz'.2),← mul_assoc,ha]
  obtain ⟨b,hb,hb'⟩ := propagate r.compact r.continuous r.stay hf.local_law P h₀ step
  refine ⟨b,hb,fun x hx => ?_⟩
  obtain ⟨O,hO,ho⟩ := hb' _ hx
  refine ⟨O ∩ S,inter_mem hO self_mem_nhdsWithin,?_⟩
  intro y hy z hz
  simpa only [r.finish hy.2,r.finish hz.2,id_eq] using ho _ hy.1 _ hz.1

end Parafree.Pro.Homology.Transport

end

