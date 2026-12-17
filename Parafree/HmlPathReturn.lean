module

public import Parafree.HmlPathSpan

/-!
# Transport modulo the central piece along a path through finitely or infinitely many patches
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


variable {S : Set Y} {o : Y} (r : ∀ y, Path o y)

theorem span_cast {x y a b : Y} {p : Path x y} (h : a = x) (k : b = y) :
    Span r S (p.cast h k) ↔ Span r S p := by
  subst a b
  rfl

theorem span_along {x y : Y} (ho : o ∈ S) (p : Path x y)
    (hl : ∀ t : I, ∃ V ∈ 𝓝 t, ∀ a ∈ V, ∀ b ∈ V, Span r S (part p.toContinuousMap a b)) :
    Span r S p := by
  let T : Set I := {t | Span r S (part p.toContinuousMap 0 t)}
  have move (a b : I) (h : Span r S (part p.toContinuousMap a b)) (ha : a ∈ T) :
      b ∈ T := span_hom r (part_join _ _ _ _) (span_trans r ha h)
  have hT : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨V,hV,h⟩ := hl t
      exact mem_of_superset hV fun a ha h' => ht (move a t (h a ha t (mem_of_mem_nhds hV)) h')
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨V,hV,h⟩ := hl t
    exact mem_of_superset hV fun a ha => move t a (h t (mem_of_mem_nhds hV) a ha) ht
  have h0 : (0:I) ∈ T := by
    have he : part p.toContinuousMap 0 0 = Path.refl (p.toContinuousMap 0) := by
      apply Path.ext
      funext u
      change p (mix u 0 0) = p 0
      rw [mix_diag]
    exact ⟨Path.refl o,fun _ => ho,by rw [he,mk_refl,mk_refl,refl_trans,trans_refl]⟩
  have h1 : Span r S (part p.toContinuousMap 0 1) :=
    show (1:I) ∈ T from hT.eq_univ ⟨_,h0⟩ ▸ mem_univ _
  apply (span_cast r p.source p.target).mp
  have he : part p.toContinuousMap 0 1 = p.cast p.source p.target := by
    apply Path.ext
    funext u
    change p (mix u 0 1) = p u
    have hm : mix u 0 1 = u := by
      apply Subtype.ext
      change (1-u.val)*0 + u.val*1 = u.val
      rw [mul_zero,mul_one,zero_add]
    rw [hm]
  rwa [← he]

theorem span_return {p : Path o o} (hr : ∀ t, r o t ∈ S) (hp : Span r S p) :
    ∃ q : Path o o, (∀ t, q t ∈ S) ∧ mk p = mk q := by
  obtain ⟨l,hl,he⟩ := hp
  refine ⟨(r o).symm.trans (l.trans (r o)),in_trans (fun _ => hr _) (in_trans hl hr),?_⟩
  rw [mk_trans,mk_trans,mk_symm,← he,← trans_assoc,symm_trans,refl_trans]

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

