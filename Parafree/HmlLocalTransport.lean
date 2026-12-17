module

public import Parafree.HmlLocalLift
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Transport along continuous paths

The labels need only satisfy the product law locally. No continuity of
the labels is assumed. The value along an interval is obtained by
developing the labels into the coefficient group.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y G K : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [Group K] {S : Set X} {f : X → X → G}

theorem Flat.pull (h : Flat S f) (p : Y → X) (hp : Continuous p) (hs : ∀ y, p y ∈ S) :
    Flat univ (fun x y => f (p x) (p y)) := by
  refine ⟨fun x => h.diag _,fun y _ => ?_⟩
  obtain ⟨V,hV,hv⟩ := h.local_law _ (hs y)
  have he : MapsTo p univ S := fun x _ => hs x
  exact ⟨p ⁻¹' V,(hp.continuousWithinAt.tendsto_nhdsWithin he) hV,
    fun _ ha _ hb _ hc => hv _ ha _ hb _ hc⟩

/-- Homotopic maps pull a flat transport back to gauge-equivalent
transports. The comparison is the identity on fixed points. -/
theorem Flat.gauge (h : Flat S f) [CompactSpace Y]
    (H : I → Y → X) (hc : Continuous (Function.uncurry H)) (hs : ∀ t y, H t y ∈ S) :
    ∃ a : Y → G, (∀ y, (∀ t, H t y = H 0 y) → a y = 1) ∧
      ∀ y, ∃ O ∈ 𝓝 y, ∀ x ∈ O, ∀ z ∈ O,
        a x * f (H 1 x) (H 1 z) = f (H 0 x) (H 0 z) * a z := by
  let P (s : I) := ∃ a : Y → G, (∀ y, (∀ t, H t y = H 0 y) → a y = 1) ∧
    ∀ y, ∃ O ∈ 𝓝 y, ∀ x ∈ O, ∀ z ∈ O,
      a x * f (H s x) (H s z) = f (H 0 x) (H 0 z) * a z
  apply propagate isCompact_univ hc.continuousOn (fun t y _ => hs t y)
    h.local_law P
  · exact ⟨1,fun _ _ => rfl,fun _ => ⟨univ,univ_mem,fun _ _ _ _ => by simp⟩⟩
  intro s t hst hP
  obtain ⟨a,ha,he⟩ := hP
  refine ⟨fun y => a y * f (H s y) (H t y),?_,?_⟩
  · intro y hy
    simp only [ha _ hy,hy s,hy t,h.diag,one_mul]
  intro y
  obtain ⟨O,hO,ho⟩ := he y
  obtain ⟨V,hV,Z,hz,hs',ht'⟩ := hst y (mem_univ _)
  rw [nhdsWithin_univ] at hV
  refine ⟨O ∩ V,inter_mem hO hV,?_⟩
  intro x hx z hz'
  rw [mul_assoc,hz _ (hs' hx.2) _ (ht' hx.2) _ (ht' hz'.2),
    ← hz _ (hs' hx.2) _ (hs' hz'.2) _ (ht' hz'.2),← mul_assoc,
    ho _ hx.1 _ hz'.1,mul_assoc]

def Develop (f : X → X → G) (p : I → X) (a : I → G) : Prop :=
  ∀ t, ∃ O ∈ 𝓝 t, ∀ x ∈ O, ∀ y ∈ O, a x * f (p x) (p y) = a y

def Travels (f : X → X → G) (p : I → X) (g : G) : Prop :=
  ∃ a : I → G, Develop f p a ∧ (a 0)⁻¹ * a 1 = g

variable {p r : I → X} {a b : I → G} {g l : G}

omit [TopologicalSpace X] in
theorem Develop.comp (h : Develop f p a) {v : I → I} (hv : Continuous v) :
    Develop f (p ∘ v) (a ∘ v) := by
  intro t
  obtain ⟨O,hO,he⟩ := h (v t)
  exact ⟨v ⁻¹' O,hv.continuousAt hO,fun _ hx _ hy => he _ hx _ hy⟩

omit [TopologicalSpace X] in
theorem Develop.unique (ha : Develop f p a) (hb : Develop f p b) :
    (a 0)⁻¹ * a 1 = (b 0)⁻¹ * b 1 := by
  let P := {t | (a 0)⁻¹ * a t = (b 0)⁻¹ * b t}
  have he (t : I) : ∃ O ∈ 𝓝 t, ∀ u ∈ O, u ∈ P ↔ t ∈ P := by
    obtain ⟨U,hU,hu⟩ := ha t
    obtain ⟨V,hV,hv⟩ := hb t
    refine ⟨U ∩ V,inter_mem hU hV,?_⟩
    intro u h
    change (a 0)⁻¹ * a u = (b 0)⁻¹ * b u ↔ _
    rw [← hu t (mem_of_mem_nhds hU) _ h.1,← hv t (mem_of_mem_nhds hV) _ h.2,
      ← mul_assoc,← mul_assoc,mul_left_inj]
    rfl
  have hc : IsClopen P := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht => by
        obtain ⟨O,hO,ho⟩ := he t
        exact mem_of_superset hO fun u hu => fun h => ht ((ho u hu).mp h)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => by
        obtain ⟨O,hO,ho⟩ := he t
        exact mem_of_superset hO fun u hu => (ho u hu).mpr ht
  have h₀ : (0 : I) ∈ P := by simp [P]
  change (1 : I) ∈ P
  rw [hc.eq_univ ⟨_,h₀⟩]
  exact mem_univ _

omit [TopologicalSpace X] in
theorem Travels.unique (hg : Travels f p g) (hl : Travels f p l) : g = l := by
  obtain ⟨a,ha,rfl⟩ := hg
  obtain ⟨b,hb,rfl⟩ := hl
  exact ha.unique hb

theorem Flat.travels (hf : Flat S f) (hp : Continuous p) (hs : ∀ t, p t ∈ S) :
    ∃ g, Travels f p g := by
  let H : I → I → X := fun t x => p (t*x)
  have hmul : Continuous (fun z : I × I => z.1*z.2) := by
    apply continuous_induced_rng.mpr
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨a,_,ha⟩ := hf.gauge H (hp.comp hmul)
    (fun _ _ => hs _)
  refine ⟨_,a,?_,rfl⟩
  intro t
  obtain ⟨O,hO,he⟩ := ha t
  refine ⟨O,hO,fun x hx y hy => ?_⟩
  simpa only [H,one_mul,zero_mul,hf.diag] using he x hx y hy

theorem Travels.square (h : Travels f p g) (hf : Flat S f) (H : I → I → X)
    (hc : Continuous (Function.uncurry H)) (hs : ∀ t u, H t u ∈ S)
    (h₀ : ∀ u, H 0 u = p u) (h₁ : ∀ u, H 1 u = r u)
    (hl : ∀ t, H t 0 = H 0 0) (hr : ∀ t, H t 1 = H 0 1) : Travels f r g := by
  obtain ⟨a,ha,he⟩ := hf.gauge H hc hs
  obtain ⟨b,hb,rfl⟩ := h
  refine ⟨fun x => b x * a x,?_,by simp only [ha _ hl,ha _ hr,mul_one,mul_one]⟩
  intro t
  obtain ⟨U,hU,hu⟩ := he t
  obtain ⟨V,hV,hv⟩ := hb t
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro x hx y hy
  rw [mul_assoc,← h₁,← h₁,hu _ hx.1 _ hy.1,h₀,h₀,← mul_assoc,hv _ hx.2 _ hy.2]

end Parafree.Pro.Homology.Transport

end
