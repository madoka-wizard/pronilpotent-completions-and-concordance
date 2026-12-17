module

public import Parafree.HmlCompatiblePaths

/-!
# Simple connectivity from path classes and a homotopy adapted to the pieces
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Routes

open Path.Homotopic.Quotient

variable {Y : Type} [TopologicalSpace Y]


variable {o : Y} {α : Type} (r : ∀ y, Path o y)

theorem coherent_null (H : C(Y,C(I,Y))) (h₀ : ∀ y, H y 0 = y)
    (hl : ∀ x, ∃ U ∈ 𝓝 x, ∃ V, MapsTo (fun y => H y 1) U V ∧ Coherent r V) :
    TrivialPi Y := by
  intro y
  let f : C(Y,Y) := ⟨fun y => H y 1,H.continuous.eval continuous_const⟩
  have hn (p : Path y y) : cls p = 1 := by
    have ha : Annulus p (p.map f.continuous) := by
      let W : C(I × I,Y) := ⟨fun a => H (p a.2) a.1,
        (H.continuous.comp (p.continuous.comp continuous_snd)).eval continuous_fst⟩
      refine ⟨⟨W,fun t => h₀ _,fun _ => rfl⟩,fun t => ?_⟩
      change H (p 0) t = H (p 1) t
      rw [p.source,p.target]
    obtain ⟨e,he⟩ := ha.base_change
    apply e.injective
    rw [he,map_one]
    apply good_loop r
    apply along r
    intro t
    obtain ⟨U,hU,V,hV,hc⟩ := hl (p t)
    refine ⟨p ⁻¹' U,p.continuous.continuousAt.preimage_mem_nhds hU,
      fun a _ b _ q hq => ?_⟩
    exact hc _ _ _ (fun u => hV (hq u))
  have ht (g : FundamentalGroup Y y) : g = 1 := by
    obtain ⟨p,rfl⟩ := cls_surj g
    exact hn p
  exact ⟨fun u v => (ht u).trans (ht v).symm⟩

theorem compression {S : Set Y} {T : α → Set Y} (ho : o ∈ S)
    (hs : IsPathConnected S) (hc : Collapsed S)
    (ht : ∀ i, IsPathConnected (T i)) (hd : ∀ i, Collapsed (T i))
    (hi : ∀ i, IsPathConnected (S ∩ T i))
    (hu : ∀ i j x, x ∈ T i → x ∈ T j → i = j)
    (cover : ∀ y, y ∈ S ∨ ∃ i, y ∈ T i)
    (H : C(Y,C(I,Y))) (h₀ : ∀ y, H y 0 = y)
    (hl : ∀ x, ∃ U ∈ 𝓝 x, MapsTo (fun y => H y 1) U S ∨
      ∃ i, MapsTo (fun y => H y 1) U (T i)) : SimplyConnectedSpace Y := by
  obtain ⟨b,hb,hb'⟩ := compatible ho hs hc ht hd hi hu cover
  have : PathConnectedSpace Y := ⟨⟨o⟩,fun x y => ⟨(b x).symm.trans (b y)⟩⟩
  apply simple_of_trivial
  apply coherent_null b H h₀
  intro x
  obtain ⟨U,hU,h | ⟨i,h⟩⟩ := hl x
  · exact ⟨U,hU,S,h,hb⟩
  exact ⟨U,hU,T i,h,hb' i⟩

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

