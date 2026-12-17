module

public import Parafree.HmlFramedExterior

/-!
# Product collars on a disjoint family of normally framed annuli
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {Y S N : Type} [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace N]
    {m : ℕ}

namespace Framing

variable (f : Framing (Fin m) (I × S) N (I × Y)) (r : Radii N)

abbrev Fiber (S : Type) (m : ℕ) (r : Radii N) := Fin m × ↥(r.disk \ r.hole) × S

def sleeve (w : I × Fiber S m r) : ↥(f.outside r ∩ f.total r) :=
  ⟨f.e w.2.1 (w.2.2.1.val,w.1,w.2.2.2),
    (f.in_outside r _ _).mpr w.2.2.1.property.2,
    mem_iUnion.mpr ⟨w.2.1,_,⟨w.2.2.1.property.1,mem_univ _⟩,rfl⟩⟩

theorem sleeve_continuous : Continuous (f.sleeve r) := by
  let swap := Homeomorph.prodComm I (Fiber S m r)
  have hc : Continuous (f.sleeve r ∘ swap.symm) := by
    apply continuous_induced_rng.mpr
    let a := Homeomorph.prodAssoc (Fin m) (↥(r.disk \ r.hole) × S) I
    let g (x : Fin m × (↥(r.disk \ r.hole) × S) × I) :=
      f.e x.1 (x.2.1.1.val,x.2.2,x.2.1.2)
    have hg : Continuous g := by
      apply continuous_prod_of_discrete_left.mpr
      intro i
      exact (f.chart i).continuous.comp
        ((continuous_subtype_val.comp continuous_fst.fst).prodMk
        (continuous_snd.prodMk continuous_fst.snd))
    exact hg.comp a.continuous
  exact hc.comp swap.continuous

theorem sleeve_bijective : Function.Bijective (f.sleeve r) := by
  constructor
  · rintro ⟨t,i,z,x⟩ ⟨s,j,w,y⟩ h
    have he : f.e i (z.val,t,x) = f.e j (w.val,s,y) := congrArg Subtype.val h
    obtain rfl := f.separate he
    obtain ⟨hz,ht,hx⟩ := Prod.mk.inj ((f.chart i).injective he) |>.imp_right Prod.mk.inj
    rw [Subtype.ext hz,ht,hx]
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨⟨z,t,x⟩,hz,rfl⟩ := (show v ∈ f.block (r.disk \ r.hole) i from
    f.cut_block r i ▸ (show v ∈ f.block r.disk i ∩ f.outside r from ⟨hi,hv⟩))
  exact ⟨(t,i,⟨z,hz.1⟩,x),rfl⟩

variable [CompactSpace S] [T2Space Y] [T2Space N]

def sleeveHomeo : (I × Fiber S m r) ≃ₜ ↥(f.outside r ∩ f.total r) := by
  have : CompactSpace ↥(r.disk \ r.hole) :=
    isCompact_iff_compactSpace.mp (r.large.diff r.small)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (f.sleeve_bijective r))
    (f.sleeve_continuous r)

def annuli (ends : ∀ i z t s, ∀ a : I, a = 0 ∨ a = 1 →
    ((f.e i (z,t,s)).1 = a ↔ t = a)) : Tube (f.outside r) (f.total r) (Fiber S m r) where
  exterior := f.closed_outside r
  thickening := f.closed_total r
  cover := f.cover r
  collar := f.sleeveHomeo r
  bottom w := ends w.2.1 w.2.2.1.val w.1 w.2.2.2 0 (Or.inl rfl)
  top w := ends w.2.1 w.2.2.1.val w.1 w.2.2.2 1 (Or.inr rfl)

end Framing

end Parafree.Pro.Homology.Transport

end

