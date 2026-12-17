module

public import Parafree.HmlCaps

/-!
# Working over all components of a tube, including the empty family
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X A G α : Type} [TopologicalSpace X] [AddCommGroup A] [Group G]
    {S U V : Set X} {b : X → X → A} {f : X → X → G}

structure Parts (S : Set X) (α : Type) where
  part : α → Set X
  sub (i) : part i ⊆ S
  cover (x : X) : x ∈ S → ∃ i, x ∈ part i
  unique {x i j} : x ∈ part i → x ∈ part j → i = j
  near (i x) : x ∈ part i → part i ∈ 𝓝[S] x

namespace Parts

def cut (p : Parts S α) (U : Set X) : Parts (S ∩ U) α where
  part i := p.part i ∩ U
  sub i := inter_subset_inter_left U (p.sub i)
  cover x hx := by
    obtain ⟨i,hi⟩ := p.cover _ hx.1
    exact ⟨i,hi,hx.2⟩
  unique hx hy := p.unique hx.1 hy.1
  near i x hx := inter_mem (nhdsWithin_mono x inter_subset_left (p.near i x hx.1))
    (nhdsWithin_mono x inter_subset_right self_mem_nhdsWithin)

theorem from_parts (p : Parts S α) {P : Set X → Prop} (h : ∀ i, Near (p.part i) P) :
    Near S P := by
  intro x hx
  obtain ⟨i,hi⟩ := p.cover _ hx
  obtain ⟨O,hO,ho⟩ := h i _ hi
  exact ⟨O,nhdsWithin_le_of_mem (p.near i _ hi) hO,ho⟩

open scoped Classical in
def assemble {Y : Type} (p : Parts S α) (d : X → Y) (a : α → X → Y) (x : X) :=
  if hx : x ∈ S then a (p.cover x hx).choose x else d x

theorem assembled {Y : Type} (p : Parts S α) (d : X → Y) (a : α → X → Y)
    {i x} (hx : x ∈ p.part i) : p.assemble d a x = a i x := by
  rw [assemble,dif_pos (p.sub i hx),p.unique (p.cover _ (p.sub i hx)).choose_spec hx]

theorem exact (p : Parts S α) (hs : ∀ i, IsPathConnected (p.part i))
    (l : ∀ i, Charts ↥(p.part i)) (ht : ∀ i, TrivialPi ↥(p.part i))
    (hb : ∀ x, b x x = 0) (he : Near S (ZeroOn (d b))) :
    ∃ a : X → A, Near S (ExactOn b a) := by
  choose a ha using fun i => exact_of_simple (hs i) (l i) (ht i) hb (he.mono (p.sub i))
  refine ⟨p.assemble 0 a,p.from_parts fun i x hx => ?_⟩
  obtain ⟨O,hO,ho⟩ := ha i x hx
  refine ⟨O ∩ p.part i,inter_mem hO self_mem_nhdsWithin,?_⟩
  intro y hy z hz
  rw [p.assembled _ _ hy.2,p.assembled _ _ hz.2,ho _ hy.1 _ hz.1]

theorem trivialize (p : Parts S α) (h : ∀ i, ∃ a, Gauge (p.part i) f 1 a) :
    ∃ a, Gauge S f 1 a := by
  choose a ha using h
  exact ⟨p.assemble 1 a,p.from_parts fun i =>
    (ha i).change (fun _ hx => (p.assembled _ _ hx).symm)⟩

theorem combine (p : Parts S α) (w : α → X → X → G) (h : ∀ i, Flat (p.part i) (w i)) :
    ∃ t, Flat S t ∧ ∀ i, Agree (p.part i) t (w i) := by
  let t := p.assemble 1 w
  have hv (i) (x : X) (hx : x ∈ p.part i) : t x = w i x := p.assembled _ _ hx
  refine ⟨t,⟨?_,p.from_parts fun i x hx => ?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := p.cover _ hx
      rw [hv i _ hi,(h i).diag]
    simp [t,assemble,hx]
  · obtain ⟨O,hO,ho⟩ := (h i).local_law _ hx
    refine ⟨O ∩ p.part i,inter_mem hO self_mem_nhdsWithin,?_⟩
    intro y hy z hz u hu
    rw [hv i _ hy.2,hv i _ hz.2,ho _ hy.1 _ hz.1 _ hu.1]
  exact fun i _ _ => ⟨p.part i,self_mem_nhdsWithin,fun x hx _ _ => congrFun (hv i x hx) _⟩

end Parts

theorem extend_closed {c : X → X → X → A} (hu : IsClosed U) (h : ∀ x, U ∈ 𝓝 x ∨ V ∈ 𝓝 x)
    (hc : Near U (ClosedOn c)) (hz : Near (V ∩ U) (ZeroOn c)) :
    Near univ (ClosedOn (zeroExtend U c)) := by
  apply Near.glue h
  · intro x hx
    obtain ⟨O,hO,ho⟩ := hc _ hx
    refine ⟨O ∩ U,inter_mem hO self_mem_nhdsWithin,?_⟩
    intro y hy z hz u hu v hv
    rw [extend_in hz.2 hu.2 hv.2,extend_in hy.2 hu.2 hv.2,
        extend_in hy.2 hz.2 hv.2,extend_in hy.2 hz.2 hu.2]
    exact ho _ hy.1 _ hz.1 _ hu.1 _ hv.1
  intro x hx
  obtain ⟨O,hO,ho⟩ := near_zero_patch hu hz x hx
  refine ⟨O,hO,?_⟩
  intro y hy z hz u hu v hv
  rw [ho _ hz _ hu _ hv,ho _ hy _ hu _ hv,ho _ hy _ hz _ hv,ho _ hy _ hz _ hu,
    sub_self,zero_add,sub_self]

theorem Caps.relative (r : Caps X) (hu : IsClosed U) (hV : IsClosed V) (h : ∀ x, U ∈ 𝓝 x ∨ V ∈ 𝓝 x)
    (p : Parts V α) (hs : ∀ i, IsPathConnected (p.part i))
    (l : ∀ i, Charts ↥(p.part i)) (ht : ∀ i, TrivialPi ↥(p.part i)) : Primitives U V := by
  classical
  intro A _ c hn hc hz
  have hn' : Normalized (zeroExtend U c) := by
    intro x y
    simp [zeroExtend,(hn x y).1,(hn x y).2]
  obtain ⟨b,hb,he⟩ := r.primitive hn' (extend_closed hu h hc hz)
  have hv : Near V (ZeroOn (d b)) := by
    intro x hx
    obtain ⟨O,hO,ho⟩ := he.mono (subset_univ V) _ hx
    obtain ⟨W,hW,hw⟩ := near_zero_patch hu hz _ hx
    refine ⟨O ∩ W,inter_mem hO hW,?_⟩
    intro y hy z hz' t ht'
    rw [ho _ hy.1 _ hz'.1 _ ht'.1,hw _ hy.2 _ hz'.2 _ ht'.2]
  obtain ⟨a,ha⟩ := p.exact hs l ht hb hv
  let g (x y : X) := if x ∈ V ∧ y ∈ V then 0 else a x + b x y - a y
  have hg : Near univ (fun O => ∀ x ∈ O, ∀ y ∈ O, g x y = a x + b x y - a y) := by
    intro x _
    by_cases hx : x ∈ V
    · obtain ⟨W,hW,hw⟩ := ha x hx
      obtain ⟨O,hO,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
      refine ⟨O,mem_nhdsWithin_of_mem_nhds hO,?_⟩
      intro y hy z hz'
      unfold g
      split
      · next hi => rw [hw _ (ho ⟨hy,hi.1⟩) _ (ho ⟨hz',hi.2⟩),sub_self]
      rfl
    exact ⟨Vᶜ,mem_nhdsWithin_of_mem_nhds (hV.isOpen_compl.mem_nhds hx),fun _ hy _ _ => if_neg fun h' => hy h'.1⟩
  refine ⟨g,fun x => by simp [g,hb],fun x hx y hy => if_pos ⟨hx,hy⟩,?_⟩
  intro x hx
  obtain ⟨O,hO,ho⟩ := he.mono (subset_univ U) _ hx
  obtain ⟨W,hW,hw⟩ := hg.mono (subset_univ U) _ hx
  refine ⟨(O ∩ W) ∩ U,inter_mem (inter_mem hO hW) self_mem_nhdsWithin,?_⟩
  intro y hy z hz' t ht'
  have ht := ho _ hy.1.1 _ hz'.1.1 _ ht'.1.1
  rw [extend_in hy.2 hz'.2 ht'.2] at ht
  rw [← ht,d,d,hw _ hz'.1.2 _ ht'.1.2,hw _ hy.1.2 _ ht'.1.2,hw _ hy.1.2 _ hz'.1.2]
  abel

end Parafree.Pro.Homology.Transport

end

