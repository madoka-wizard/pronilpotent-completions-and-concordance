module

public import Parafree.HmlLocalGauge

/-!
# Gluing and uniqueness of gauges
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {S U V : Set X}
    {f g : X → X → G} {a b : X → G}

theorem Near.mono {P : Set X → Prop} (h : Near U P) (hs : S ⊆ U) : Near S P := by
  intro x hx
  obtain ⟨O,hO,ho⟩ := h x (hs hx)
  exact ⟨O,nhdsWithin_mono x hs hO,ho⟩

theorem Near.glue {P : Set X → Prop} (h : ∀ x, U ∈ 𝓝 x ∨ V ∈ 𝓝 x)
    (hu : Near U P) (hv : Near V P) : Near univ P := by
  intro x _
  rw [nhdsWithin_univ]
  rcases h x with hx|hx
  · simpa only [nhdsWithin_eq_nhds.mpr hx] using hu x (mem_of_mem_nhds hx)
  simpa only [nhdsWithin_eq_nhds.mpr hx] using hv x (mem_of_mem_nhds hx)

theorem Flat.mono (h : Flat U f) (hs : S ⊆ U) : Flat S f :=
  ⟨h.diag,h.local_law.mono hs⟩

def restrictLabels (S : Set X) (f : X → X → G) (x y : S) := f x.val y.val

theorem Flat.restrict (h : Flat S f) : Flat univ (restrictLabels S f) :=
  h.pull _ continuous_subtype_val (fun x => x.property)

theorem Gauge.change (h : Gauge S f g a) (he : EqOn a b S) : Gauge S f g b := by
  intro x hx
  obtain ⟨O,hO,ho⟩ := h x hx
  refine ⟨O ∩ S,inter_mem hO self_mem_nhdsWithin,?_⟩
  intro u hu v hv
  rw [← he hu.2,← he hv.2,ho _ hu.1 _ hv.1]

theorem Gauge.unique (hf : Flat S g) (hs : IsPathConnected S)
    (h : Gauge S f g a) (k : Gauge S f g b) {x : X} (hx : x ∈ S) (he : a x = b x) :
    EqOn a b S := by
  intro y hy
  obtain ⟨p,hp⟩ := hs.joinedIn x hx y hy
  obtain ⟨w,hw⟩ := hf.travels p.continuous hp
  have ht := (h.travel p.continuous hp hw).unique (k.travel p.continuous hp hw)
  rw [p.source,p.target,he] at ht
  exact mul_left_cancel ht

theorem Gauge.glue (hf : Flat univ g) (hc : ∀ x, U ∈ 𝓝 x ∨ V ∈ 𝓝 x)
    (hs : IsPathConnected (U ∩ V)) (h : Gauge U f g a) (k : Gauge V f g b)
    {x : X} (hx : x ∈ U ∩ V) (he : a x = b x) :
    ∃ c, c x = a x ∧ Gauge univ f g c := by
  classical
  let c (t : X) := if t ∈ U then a t else b t
  have ha : EqOn a c U := fun _ hu => (if_pos hu).symm
  have hab := Gauge.unique (hf.mono (subset_univ _)) hs
    (Near.mono h inter_subset_left) (Near.mono k inter_subset_right) hx he
  have hb : EqOn b c V := by
    intro y hy
    unfold c
    split
    · next hu => exact (hab ⟨hu,hy⟩).symm
    rfl
  exact ⟨c,(ha hx.1).symm,Near.glue hc (h.change ha) (k.change hb)⟩

open scoped Classical in
def extra (S : Set X) (a : ↥S → G) (x : X) := if hx : x ∈ S then a ⟨x,hx⟩ else 1

omit [TopologicalSpace X] in
theorem extra_val (a : ↥S → G) (x : S) : extra S a x.val = a x := by simp [extra,x.property]

theorem Flat.compare (hf : Flat S f) (hg : Flat S g) (hs : IsPathConnected S)
    (l : Charts ↥S) (o : S)
    (h : ∀ p : Path o o, hf.restrict.weight p = hg.restrict.weight p) :
    ∃ a : X → G, a o.val = 1 ∧ Gauge S f g a := by
  have : PathConnectedSpace ↥S := isPathConnected_iff_pathConnectedSpace.mp hs
  obtain ⟨a,ha,he⟩ := Flat.gauge_of_loops hf.restrict hg.restrict l o h
  refine ⟨extra S a,(extra_val a o).trans ha,?_⟩
  intro x hx
  obtain ⟨O,hO,ho⟩ := he ⟨x,hx⟩ (mem_univ _)
  rw [nhdsWithin_univ] at hO
  rw [nhdsWithin_eq_map_subtype_coe hx]
  refine ⟨Subtype.val '' O,Filter.image_mem_map hO,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [extra_val,extra_val]
  exact ho u hu v hv

theorem Flat.constant {o : S} (p : Path o o) :
    (Flat.one (G := G) S).restrict.weight p = 1 := by
  apply ((Flat.one S).restrict.follows p).unique
  exact ⟨1,fun _ => ⟨univ,univ_mem,fun _ _ _ _ => one_mul _⟩,by simp⟩

theorem Flat.compare_simple (hf : Flat S f) (hg : Flat S g) (hs : IsPathConnected S)
    (l : Charts ↥S) (o : S) (h : ∀ p : Path o o, p.Homotopic (Path.refl o)) :
    ∃ a : X → G, a o.val = 1 ∧ Gauge S f g a := by
  apply hf.compare hg hs l o
  intro p
  have he {v : X → X → G} (hv : Flat S v) : hv.restrict.weight p = 1 := by
    rw [← hv.restrict.still o]
    exact ((hv.restrict.follows _).homotopy hv.restrict (h p)).unique (hv.restrict.follows _)
  rw [he hf,he hg]

end Parafree.Pro.Homology.Transport

end

