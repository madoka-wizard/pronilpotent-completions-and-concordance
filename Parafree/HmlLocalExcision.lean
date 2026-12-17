module

public import Parafree.HmlLocalCochain

/-!
# Excision for the local obstruction to a central lift

Let U be the closed exterior and V a thickened tube. Their interiors
cover the ambient space. Both the ambient space and the overlap can
be slid to the initial end B, the latter staying in the exterior.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]
  {U V B : Set X}

structure Cylinder (U V B : Set X) where
  closed : IsClosed U
  cover (x : X) : U ∈ 𝓝 x ∨ V ∈ 𝓝 x
  ambient : Slide univ univ B
  overlap : Slide (U ∩ V) U B

omit [TopologicalSpace X] in
theorem subtract_closed {c : X → X → X → A} (b : X → X → A)
    (h : ClosedOn c U) : ClosedOn (c - d b) U := by
  intro x hx y hy z hz r hr
  simp only [Pi.sub_apply,d]
  refine Eq.trans ?_ (h x hx y hy z hz r hr)
  abel

omit [TopologicalSpace X] in
theorem subtract_normal {c : X → X → X → A} {b : X → X → A}
    (hn : Normalized c) (hb : ∀ x, b x x = 0) : Normalized (c - d b) := by
  intro x y
  simp only [Pi.sub_apply,d,hn x y,hb,sub_self,add_zero,zero_sub,neg_add_cancel,and_self]

open scoped Classical in
def zeroExtend (U : Set X) (c : X → X → X → A) (x y z : X) : A :=
  if x ∈ U ∧ y ∈ U ∧ z ∈ U then c x y z else 0

omit [TopologicalSpace X] in
theorem extend_in {x y z : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (c : X → X → X → A) : zeroExtend U c x y z = c x y z :=
  if_pos ⟨hx,hy,hz⟩

omit [TopologicalSpace X] in
theorem zero_patch {c : X → X → X → A} {W : Set X} (h : ZeroOn c (W ∩ U)) :
    ZeroOn (zeroExtend U c) W := by
  intro x hx y hy z hz
  unfold zeroExtend
  split
  · next he => exact h x ⟨hx,he.1⟩ y ⟨hy,he.2.1⟩ z ⟨hz,he.2.2⟩
  rfl

theorem near_zero_patch {c : X → X → X → A} (hu : IsClosed U)
    (hz : Near (B ∩ U) (ZeroOn c)) : Near B (ZeroOn (zeroExtend U c)) := by
  intro x hx
  by_cases h : x ∈ U
  · obtain ⟨V,hV,he⟩ := hz x ⟨hx,h⟩
    obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    refine ⟨O ∩ B,inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,
      zero_patch ?_⟩
    rw [inter_assoc]
    exact fun _ ha _ hb _ hd => he _ (hsub ha) _ (hsub hb) _ (hsub hd)
  refine ⟨Uᶜ,mem_nhdsWithin_of_mem_nhds (hu.isOpen_compl.mem_nhds h),zero_patch ?_⟩
  exact fun _ he => (he.1 he.2).elim

theorem patch_closed {c : X → X → X → A} (h : Cylinder U V B)
    (hc : Near U (ClosedOn c)) (hz : Near (U ∩ V) (ZeroOn c)) :
    Near univ (ClosedOn (zeroExtend U c)) := by
  intro x _
  rw [nhdsWithin_univ]
  rcases h.cover x with hx|hx
  · obtain ⟨O,hO,he⟩ := hc x (mem_of_mem_nhds hx)
    rw [nhdsWithin_eq_nhds.mpr hx] at hO
    refine ⟨O ∩ U,inter_mem hO hx,?_⟩
    intro a ha b hb d hd e he'
    rw [extend_in hb.2 hd.2 he'.2,extend_in ha.2 hd.2 he'.2,
      extend_in ha.2 hb.2 he'.2,extend_in ha.2 hb.2 hd.2]
    exact he _ ha.1 _ hb.1 _ hd.1 _ he'.1
  rw [inter_comm] at hz
  obtain ⟨O,hO,he⟩ := near_zero_patch h.closed hz _ (mem_of_mem_nhds hx)
  rw [nhdsWithin_eq_nhds.mpr hx] at hO
  refine ⟨O,hO,?_⟩
  intro a ha b hb d hd e he'
  rw [he _ hb _ hd _ he',he _ ha _ hd _ he',he _ ha _ hb _ he',he _ ha _ hb _ hd,
    sub_self,zero_add,sub_self]

/-- Vanishing in relative degree two for arbitrary discrete coefficients. -/
theorem Cylinder.primitive (h : Cylinder U V B) {c : X → X → X → A}
    (hn : Normalized c) (hc : Near U (ClosedOn c)) (hz : Near (B ∩ U) (ZeroOn c)) :
    ∃ b : X → X → A, (∀ x, b x x = 0) ∧
      (∀ x ∈ B, ∀ y ∈ B, b x y = 0) ∧ Near U (PrimitiveOn c b) := by
  classical
  obtain ⟨k,hk,hfix,hprim⟩ := h.overlap.primitive hn hc hz
  let l (x y : X) := if x ∈ B ∧ y ∈ B then 0 else k x y
  have hl (x) : l x x = 0 := by simp [l,hk]
  have hb (x) (hx : x ∈ B) (y) (hy : y ∈ B) : l x y = 0 := if_pos ⟨hx,hy⟩
  have ho (x) (hx : x ∈ U ∩ V) (y) (hy : y ∈ U ∩ V) : l x y = k x y := by
    unfold l
    split
    · next he => exact (hfix _ ⟨he.1,hx⟩ _ ⟨he.2,hy⟩).symm
    rfl
  have hc' : Near U (ClosedOn (c - d l)) := by
    intro x hx
    obtain ⟨O,hO,he⟩ := hc _ hx
    exact ⟨O,hO,subtract_closed _ he⟩
  have hz' : Near (B ∩ U) (ZeroOn (c - d l)) := by
    intro x hx
    obtain ⟨O,hO,he⟩ := hz _ hx
    refine ⟨O ∩ (B ∩ U),inter_mem hO self_mem_nhdsWithin,?_⟩
    intro a ha b hd e he'
    simp only [Pi.sub_apply,d,he _ ha.1 _ hd.1 _ he'.1,hb _ ha.2.1 _ hd.2.1,
      hb _ ha.2.1 _ he'.2.1,hb _ hd.2.1 _ he'.2.1,sub_self,zero_add]
  have hv : Near (U ∩ V) (ZeroOn (c - d l)) := by
    intro x hx
    obtain ⟨O,hO,he⟩ := hprim _ hx
    refine ⟨O ∩ (U ∩ V),inter_mem hO self_mem_nhdsWithin,?_⟩
    intro a ha b hd e he'
    simp only [Pi.sub_apply,d,ho _ ha.2 _ hd.2,ho _ ha.2 _ he'.2,ho _ hd.2 _ he'.2]
    exact sub_eq_zero.mpr (he _ ha.1 _ hd.1 _ he'.1).symm
  have hn' : Normalized (zeroExtend U (c - d l)) := by
    intro x y
    simp [zeroExtend,(subtract_normal hn hl x y).1,(subtract_normal hn hl x y).2]
  obtain ⟨m,hm,hm',hp⟩ := h.ambient.primitive hn' (patch_closed h hc' hv)
    (by rw [inter_univ]; exact near_zero_patch h.closed hz')
  refine ⟨m+l,fun x => by simp [hm,hl],?_,?_⟩
  · intro x hx y hy
    simp only [Pi.add_apply,hm' _ ⟨hx,mem_univ _⟩ _ ⟨hy,mem_univ _⟩,hb _ hx _ hy,add_zero]
  intro x hx
  obtain ⟨O,hO,he⟩ := hp x (mem_univ _)
  rw [nhdsWithin_univ] at hO
  refine ⟨O ∩ U,inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,?_⟩
  intro a ha b hd e he'
  calc
    _ = d m a b e + d l a b e := by simp only [d,Pi.add_apply]; abel
    _ = _ := by
      rw [he _ ha.1 _ hd.1 _ he'.1,extend_in ha.2 hd.2 he'.2]
      exact sub_add_cancel _ _

end Parafree.Pro.Homology.Transport

end
