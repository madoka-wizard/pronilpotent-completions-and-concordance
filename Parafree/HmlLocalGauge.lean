module

public import Parafree.HmlRealLink

/-!
# Comparing flat transports by their values on based loops
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {S : Set X}
    {f g : X → X → G} {a : X → G} {x y z : X}

def Gauge (S : Set X) (f g : X → X → G) (a : X → G) : Prop :=
  Near S (fun O => ∀ x ∈ O, ∀ y ∈ O, a x * f x y = g x y * a y)

def Flat.weight (hf : Flat univ f) (p : Path x y) : G :=
  (hf.travels p.continuous (fun _ => mem_univ _)).choose

theorem Flat.follows (hf : Flat univ f) (p : Path x y) : Travels f p (hf.weight p) :=
  (hf.travels p.continuous (fun _ => mem_univ _)).choose_spec

theorem Flat.join (hf : Flat univ f) (p : Path x y) (q : Path y z) :
    hf.weight (p.trans q) = hf.weight p * hf.weight q :=
  (hf.follows _).unique ((hf.follows p).trans (hf.follows q) hf)

theorem Flat.small (hf : Flat univ f) {O : Set X} (h : Law f O)
    (p : Path x y) (hp : ∀ t, p t ∈ O) : hf.weight p = f x y := by
  have hx : x ∈ O := p.source ▸ hp 0
  apply (hf.follows p).unique
  refine ⟨fun t => f x (p t),fun t => ⟨univ,univ_mem,?_⟩,?_⟩
  · exact fun _ _ _ _ => h _ hx _ (hp _) _ (hp _)
  simp only [p.source,p.target,hf.diag,inv_one,one_mul]

theorem Flat.still (hf : Flat univ f) (x : X) : hf.weight (Path.refl x) = 1 := by
  apply (hf.follows _).unique
  exact ⟨1,fun _ => ⟨univ,univ_mem,fun _ _ _ _ => by simp [hf.diag]⟩,by simp⟩

theorem Flat.back (hf : Flat univ f) (p : Path x y) : hf.weight p.symm = (hf.weight p)⁻¹ := by
  have h := ((hf.follows (p.trans p.symm)).homotopy hf
    (Path.Homotopic.trans_symm _)).unique (hf.follows _)
  rw [hf.join,hf.still] at h
  exact eq_inv_of_mul_eq_one_right h

theorem Flat.gauge_of_loops [PathConnectedSpace X] (hf : Flat univ f) (hg : Flat univ g)
    (l : Charts X) (o : X) (h : ∀ p : Path o o, hf.weight p = hg.weight p) :
    ∃ a : X → G, a o = 1 ∧ Gauge univ f g a := by
  let r (x : X) := PathConnectedSpace.somePath o x
  let a (x : X) := (hg.weight (r x))⁻¹ * hf.weight (r x)
  have he (x y : X) (p : Path x y) : a x * hf.weight p = hg.weight p * a y := by
    have hw := h (((r x).trans p).trans (r y).symm)
    rw [hf.join,hf.join,hg.join,hg.join,hf.back,hg.back] at hw
    unfold a
    rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc (hg.weight (r x)),
      ← mul_assoc (hg.weight (r x) * _),← hw,inv_mul_cancel_right]
  refine ⟨a,by simp [a,h],?_⟩
  intro t ht
  obtain ⟨O,hO,ho⟩ := hf.local_law t ht
  obtain ⟨V,hV,hv⟩ := hg.local_law t ht
  rw [nhdsWithin_univ] at hO hV
  obtain ⟨W,hW,hs,hp⟩ := l.paths t _ (inter_mem hO hV)
  refine ⟨W,mem_nhdsWithin_of_mem_nhds hW,?_⟩
  intro x hx y hy
  let q := hp.joinedIn x hx y hy
  have hh := he x y q.somePath
  rw [hf.small ho _ (fun t => (hs (q.somePath_mem t)).1),
    hg.small hv _ (fun t => (hs (q.somePath_mem t)).2)] at hh
  exact hh

theorem Gauge.travel (h : Gauge S f g a) {p : I → X} {v : G}
    (hp : Continuous p) (hs : ∀ t, p t ∈ S) (ht : Travels g p v) :
    Travels f p ((a (p 0))⁻¹ * v * a (p 1)) := by
  obtain ⟨b,hb,rfl⟩ := ht
  refine ⟨fun t => b t * a (p t),?_,by rw [mul_inv_rev]; simp only [mul_assoc]⟩
  intro t
  obtain ⟨O,hO,ho⟩ := hb t
  obtain ⟨V,hV,hv⟩ := h _ (hs t)
  have hm : MapsTo p univ S := fun x _ => hs x
  have hn : p ⁻¹' V ∈ 𝓝 t := by
    rw [← nhdsWithin_univ]
    exact (hp.continuousWithinAt.tendsto_nhdsWithin hm) hV
  refine ⟨O ∩ p ⁻¹' V,inter_mem hO hn,?_⟩
  intro x hx y hy
  rw [mul_assoc,hv _ hx.2 _ hy.2,← mul_assoc,ho _ hx.1 _ hy.1]

theorem Flat.one (S : Set X) : Flat S (1 : X → X → G) :=
  ⟨fun _ => rfl,fun _ _ => ⟨univ,univ_mem,fun _ _ _ _ _ _ => one_mul _⟩⟩

theorem Gauge.loop (h : Gauge S f 1 a) {p : I → X}
    (hp : Continuous p) (hs : ∀ t, p t ∈ S) (he : p 0 = p 1) : Travels f p 1 := by
  have ht : Travels (1 : X → X → G) p 1 :=
    ⟨1,fun _ => ⟨univ,univ_mem,fun _ _ _ _ => one_mul _⟩,by simp⟩
  simpa only [he,mul_one,inv_mul_cancel] using h.travel hp hs ht

end Parafree.Pro.Homology.Transport

end

