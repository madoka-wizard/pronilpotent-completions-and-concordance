module

public import Parafree.HmlMarkedSurgery

/-!
# Degree two on a space covered by two contractible caps
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {S L R : Set X}
    {c : X → X → X → A} {b g : X → X → A}

def ExactOn (b : X → X → A) (a : X → A) (O : Set X) : Prop :=
  ∀ x ∈ O, ∀ y ∈ O, a x + b x y = a y

theorem exact_of_simple (hs : IsPathConnected S) (l : Charts ↥S) (ht : TrivialPi ↥S)
    (hb : ∀ x, b x x = 0) (he : Near S (ZeroOn (d b))) :
    ∃ a : X → A, Near S (ExactOn b a) := by
  let f (x y) := Multiplicative.ofAdd (b x y)
  have hf : Flat S f := by
    refine ⟨fun x => congrArg Multiplicative.ofAdd (hb x),?_⟩
    intro x hx
    obtain ⟨O,hO,ho⟩ := he x hx
    refine ⟨O,hO,?_⟩
    intro u hu v hv w hw
    apply Multiplicative.toAdd.injective
    change b u v + b v w = b u w
    calc
      _ = d b u v w + b u w := by unfold d; abel
      _ = _ := by rw [ho _ hu _ hv _ hw,zero_add]
  obtain ⟨x,hx⟩ := hs.nonempty
  let o : S := ⟨x,hx⟩
  obtain ⟨a,_,ha⟩ := hf.compare_simple (Flat.one S) hs l o
    (fun p => Path.Homotopic.Quotient.eq.mp ((ht o).elim (cls p) (cls (Path.refl o))))
  refine ⟨fun x => (a x).toAdd,fun x hx => ?_⟩
  obtain ⟨W,hW,hw⟩ := ha x hx
  refine ⟨W,hW,?_⟩
  intro y hy z hz
  have hv := hw y hy z hz
  simp only [Pi.one_apply,one_mul] at hv
  exact congrArg Multiplicative.toAdd hv

theorem Slide.cap {x : X} (r : Slide S S {x}) (hx : x ∈ S) :
    ContractibleSpace ↥S := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  let m (z : I × ↥S) := (z.1,z.2.val)
  have hm : Continuous m := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hr := r.continuous.comp_continuous hm (fun z => ⟨mem_univ _,z.2.property⟩)
  let H : C(I × ↥S,↥S) := ⟨fun z => ⟨r.H z.1 z.2.val,r.stay z.1 z.2.property⟩,hr.subtype_mk _⟩
  let F : ContinuousMap.Homotopy (ContinuousMap.const ↥S (⟨x,hx⟩ : ↥S)) (ContinuousMap.id ↥S) :=
    ⟨H,fun z => Subtype.ext (r.start z.property).1,fun z => Subtype.ext (r.finish z.property)⟩
  exact ⟨⟨x,hx⟩,⟨F.symm⟩⟩

theorem Slide.on_cap {x : X} (r : Slide S S {x}) (hn : Normalized c)
    (hc : Near univ (ClosedOn c)) :
    ∃ b : X → X → A, (∀ x, b x x = 0) ∧ Near S (PrimitiveOn c b) := by
  have hz : Near ({x} ∩ S) (ZeroOn c) := by
    intro y _
    refine ⟨{x} ∩ S,self_mem_nhdsWithin,?_⟩
    rintro _ ⟨rfl,_⟩ _ ⟨rfl,_⟩ _ ⟨rfl,_⟩
    exact (hn _ _).1
  obtain ⟨b,hb,_,he⟩ := r.primitive hn (hc.mono (subset_univ S)) hz
  exact ⟨b,hb,he⟩

structure Caps (X : Type) [TopologicalSpace X] where
  L : Set X
  R : Set X
  meet : Pieces L R
  a : ↥L
  z : ↥R
  first : Slide L L {a.val}
  last : Slide R R {z.val}
  band : TrivialPi ↥(L ∩ R)

theorem Caps.simple [CompactSpace X] [T2Space X] (h : Caps X) : TrivialPi X := by
  have := h.first.cap h.a.property
  have := h.last.cap h.z.property
  exact trivial_of_caps h.meet

theorem exact_difference (hs : IsPathConnected S) (l : Charts ↥S) (ht : TrivialPi ↥S)
    (hb : ∀ x, b x x = 0) (hg : ∀ x, g x x = 0)
    (he : Near S (PrimitiveOn c b)) (hk : Near S (PrimitiveOn c g)) :
    ∃ a : X → A, Near S (ExactOn (b - g) a) := by
  apply exact_of_simple hs l ht (by intro x; simp [hb,hg])
  intro x hx
  obtain ⟨O,hO,ho⟩ := he _ hx
  obtain ⟨W,hW,hw⟩ := hk _ hx
  refine ⟨O ∩ W,inter_mem hO hW,?_⟩
  intro u hu v hv w hw'
  calc
    _ = d b u v w - d g u v w := by simp only [d,Pi.sub_apply]; abel
    _ = 0 := by rw [ho _ hu.1 _ hv.1 _ hw'.1,hw _ hu.2 _ hv.2 _ hw'.2,sub_self]

theorem Caps.primitive (h : Caps X) (hn : Normalized c) (hc : Near univ (ClosedOn c)) :
    ∃ b : X → X → A, (∀ x, b x x = 0) ∧ Near univ (PrimitiveOn c b) := by
  classical
  obtain ⟨b,hb,he⟩ := h.first.on_cap hn hc
  obtain ⟨g,hg,hk⟩ := h.last.on_cap hn hc
  obtain ⟨a,ha⟩ := exact_difference h.meet.pathW h.meet.chartW h.band hb hg
    (he.mono inter_subset_left) (hk.mono inter_subset_right)
  let f (x y : X) := if x ∈ h.L ∧ y ∈ h.L then a x + b x y - a y else g x y
  refine ⟨f,fun x => by simp [f,hb,hg],Near.glue h.meet.cover ?_ ?_⟩
  · intro x hx
    obtain ⟨O,hO,ho⟩ := he _ hx
    refine ⟨O ∩ h.L,inter_mem hO self_mem_nhdsWithin,?_⟩
    intro u hu v hv w hw
    rw [← ho _ hu.1 _ hv.1 _ hw.1]
    simp only [d,f,hu.2,hv.2,hw.2,and_self,if_true]
    abel
  intro x hx
  obtain ⟨O,hO,ho⟩ := hk _ hx
  have hh : ∃ W ∈ 𝓝[h.R] x, ∀ y ∈ W, ∀ z ∈ W, f y z = g y z := by
    by_cases hl : x ∈ h.L
    · obtain ⟨W,hW,hw⟩ := ha x ⟨hl,hx⟩
      obtain ⟨V,hV,hv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
      refine ⟨V ∩ h.R,inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin,?_⟩
      intro y hy z hz
      unfold f
      split
      · next h' =>
        have he' := hw _ (hv ⟨hy.1,h'.1,hy.2⟩) _ (hv ⟨hz.1,h'.2,hz.2⟩)
        simp only [Pi.sub_apply] at he'
        rw [← he']
        abel
      rfl
    exact ⟨h.Lᶜ,mem_nhdsWithin_of_mem_nhds (h.meet.left.isOpen_compl.mem_nhds hl),
      fun _ hy _ _ => if_neg fun h' => hy h'.1⟩
  obtain ⟨W,hW,hw⟩ := hh
  refine ⟨O ∩ W,inter_mem hO hW,?_⟩
  intro u hu v hv w hw'
  rw [← ho _ hu.1 _ hv.1 _ hw'.1,d,d,hw _ hv.2 _ hw'.2,hw _ hu.2 _ hw'.2,hw _ hu.2 _ hv.2]

end Parafree.Pro.Homology.Transport

end

