module

public import Parafree.HmlSurgeryToSlice

/-!
# Transport modulo loops contained in a designated subspace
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


variable {S V : Set Y} {o : Y} (r : ∀ y, Path o y)

def Span (S : Set Y) {x y : Y} (p : Path x y) : Prop :=
  ∃ l : Path o o, (∀ t, l t ∈ S) ∧
    (mk (r x)).trans (mk p) = (mk l).trans (mk (r y))

theorem span_trans {x y z : Y} {p : Path x y} {q : Path y z}
    (hp : Span r S p) (hq : Span r S q) : Span r S (p.trans q) := by
  obtain ⟨a,ha,h₁⟩ := hp
  obtain ⟨b,hb,h₂⟩ := hq
  exact ⟨a.trans b,in_trans ha hb,by rw [mk_trans,← trans_assoc,h₁,trans_assoc,h₂,
    ← trans_assoc,← mk_trans]⟩

theorem span_hom {x y : Y} {p q : Path x y} (he : p.Homotopic q)
    (hp : Span r S p) : Span r S q := by
  obtain ⟨a,ha,h⟩ := hp
  exact ⟨a,ha,by rw [← Path.Homotopic.Quotient.eq.mpr he,h]⟩

theorem span_conjugate {x y : Y} {p : Path x y} (hx : ∀ t, r x t ∈ S)
    (hy : ∀ t, r y t ∈ S) (hp : ∀ t, p t ∈ S) : Span r S p := by
  refine ⟨((r x).trans p).trans (r y).symm,in_trans (in_trans hx hp) (fun t => hy _),?_⟩
  rw [mk_trans,mk_trans,mk_symm,trans_assoc _ (mk (r y)).symm,symm_trans,trans_refl]

def Return (S V : Set Y) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ p : Path x y, (∀ t, p t ∈ V) →
    ∃ q : Path x y, (∀ t, q t ∈ S) ∧ mk p = mk q

theorem span_side (hh : Return S V) (hr : ∀ y ∈ V, BasedIn S V (r y))
    {x y : Y} (p : Path x y) (hp : ∀ t, p t ∈ V) : Span r S p := by
  obtain ⟨a,u,v,hu,hv,hx⟩ := hr x (p.source ▸ hp 0)
  obtain ⟨b,w,s,hw,hs,hy⟩ := hr y (p.target ▸ hp 1)
  obtain ⟨l,hl,he⟩ := hh _ (u.target ▸ hu 1) _ (w.target ▸ hw 1)
    ((v.trans p).trans s.symm) (in_trans (in_trans hv hp) fun t => hs _)
  refine ⟨(u.trans l).trans w.symm,in_trans (in_trans hu hl) (fun _ => hw _),?_⟩
  rw [hx,hy,← mk_trans,← mk_trans]
  simp only [mk_trans,mk_symm,trans_assoc] at he ⊢
  rw [← he]
  rw [← trans_assoc (mk w).symm,symm_trans,refl_trans,trans_assoc,trans_assoc (mk p),symm_trans,trans_refl]

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

