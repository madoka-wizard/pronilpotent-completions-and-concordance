module

public import Parafree.HmlCocoreExterior

/-!
# A local criterion for coherence of based path classes along an arbitrary path
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Routes

open Path.Homotopic.Quotient

variable {Y : Type} [TopologicalSpace Y] {o : Y} (r : ∀ y, Path o y)


def Good {x y : Y} (p : Path x y) : Prop := (mk (r x)).trans (mk p) = mk (r y)

theorem good_trans {x y z : Y} {p : Path x y} {q : Path y z}
    (hp : Good r p) (hq : Good r q) : Good r (p.trans q) := by
  unfold Good at *
  rw [mk_trans,← trans_assoc,hp,hq]

theorem good_homotopy {x y : Y} {p q : Path x y} (he : p.Homotopic q)
    (hp : Good r p) : Good r q := by
  unfold Good at *
  rw [← Path.Homotopic.Quotient.eq.mpr he,hp]

theorem good_cast {x y a b : Y} {p : Path x y} (h : a = x) (k : b = y) :
    Good r (p.cast h k) ↔ Good r p := by
  subst a b
  rfl

theorem good_loop {x : Y} {p : Path x x} (h : Good r p) : cls p = 1 := by
  have hh := congrArg (fun v => (mk (r x)).symm.trans v) h
  change (mk (r x)).symm.trans ((mk (r x)).trans (mk p)) = (mk (r x)).symm.trans (mk (r x)) at hh
  rw [← trans_assoc,symm_trans,refl_trans] at hh
  exact hh

theorem along {x y : Y} (p : Path x y)
    (hl : ∀ t : I, ∃ V ∈ 𝓝 t, ∀ a ∈ V, ∀ b ∈ V, ∀ q : Path a b,
      (∀ u, q u ∈ V) → Good r (q.map p.continuous)) : Good r p := by
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  let T : Set I := {t | ∀ u : Path 0 t, Good r (u.map p.continuous)}
  have small (t : I) : ∃ W ∈ 𝓝 t, ∀ a ∈ W, ∀ b ∈ W, a ∈ T → b ∈ T := by
    obtain ⟨V,hV,h⟩ := hl t
    have hb : LocalBasis I := convex_basis (convex_Icc (0:ℝ) 1)
    obtain ⟨W,hW,hw,hc⟩ := hb.charts.paths _ V hV
    refine ⟨W,hW,fun a ha b h' ht u => ?_⟩
    obtain ⟨v,hv⟩ := hc.joinedIn _ ha _ h'
    let w := PathConnectedSpace.somePath (0:I) a
    apply good_homotopy r ((SimplyConnectedSpace.paths_homotopic (w.trans v) u).map p.toContinuousMap)
    rw [Path.map_trans]
    exact good_trans r (ht w) (h _ (hw ha) _ (hw h') v fun s => hw (hv s))
  have hT : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨W,hW,h⟩ := small t
      exact mem_of_superset hW fun a ha h' => ht (h a ha t (mem_of_mem_nhds hW) h')
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨W,hW,h⟩ := small t
    exact mem_of_superset hW fun a ha => h t (mem_of_mem_nhds hW) a ha ht
  have h0 : (0:I) ∈ T := by
    intro u
    apply good_homotopy r ((SimplyConnectedSpace.paths_homotopic (Path.refl 0) u).map p.toContinuousMap)
    exact trans_refl _
  have h1 : (1:I) ∈ T := hT.eq_univ ⟨_,h0⟩ ▸ mem_univ _
  exact (good_cast r p.source p.target).mp (h1 Path.id)

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

