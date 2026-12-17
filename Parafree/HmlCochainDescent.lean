module

public import Parafree.HmlDescentLaw

/-!
# Pasting local transports along disjoint disk boundaries
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {X T E : Type} [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup E]

namespace Attachment

variable [CompactSpace T] [T2Space T] [ProperSpace E] (d : Attachment m X T E)

variable {G : Type} [Group G] {f : X → X → G}


def side (z : T × Skin E) : T × UnitDisk E := (z.1,rim z.2)

theorem side_closed : IsClosedEmbedding (side (T := T) (E := E)) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk (rim_continuous.comp continuous_snd)
  exact fun _ _ h => Prod.ext (Prod.mk.inj h).1 (rim_inj (Prod.mk.inj h).2)

theorem coincidence (i : Fin m) (x : T × UnitDisk E) (u : X)
    (h : d.into u = d.piece i x) : ∃ z, side z = x ∧ d.wall i z = u := by
  obtain ⟨⟨j,v⟩,rfl,he⟩ := d.weld.meet.mp h
  change (j,side v) = (i,x) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨v,rfl,rfl⟩

theorem paste (k : Fin m → (T × UnitDisk E) → (T × UnitDisk E) → G)
    (h : ∀ i, Agree univ (fun x y => k i (side x) (side y))
      (fun x y => f (d.wall i x) (d.wall i y))) :
    ∃ w : d.Space → d.Space → G, (∀ a b, w (d.into a) (d.into b) = f a b) ∧
      ∀ i, Agree univ (k i) (fun x y => w (d.piece i x) (d.piece i y)) := by
  classical
  let g (x y : Fin m × T × UnitDisk E) := k x.1 x.2 y.2
  let v := Function.extend d.weld.right
    (fun x => Function.extend d.weld.right (g x) 1) 1
  let w (x y : d.Space) :=
    if h : ∃ a b, d.into a = x ∧ d.into b = y then
      f h.choose h.choose_spec.choose else v x y
  have hw (a b : X) : w (d.into a) (d.into b) = f a b := by
    unfold w
    split
    · next h' =>
      exact congrArg₂ f (d.weld.left_inj h'.choose_spec.choose_spec.1)
        (d.weld.left_inj h'.choose_spec.choose_spec.2)
    · next h' => exact False.elim (h' ⟨a,b,rfl,rfl⟩)
  refine ⟨w,hw,fun i x _ => ?_⟩
  have hm : ∃ O ∈ 𝓝 x, ∀ a, side a ∈ O → ∀ b, side b ∈ O →
      k i (side a) (side b) = f (d.wall i a) (d.wall i b) := by
    by_cases hx : x ∈ range side
    · obtain ⟨z,rfl⟩ := hx
      obtain ⟨U,hU,hu⟩ := h i z (mem_univ _)
      rw [nhdsWithin_univ,side_closed.isEmbedding.isInducing.nhds_eq_comap] at hU
      obtain ⟨W,hW,hw'⟩ := mem_comap.mp hU
      exact ⟨W,hW,fun a ha b hb => hu _ (hw' ha) _ (hw' hb)⟩
    exact ⟨_,side_closed.isClosed_range.isOpen_compl.mem_nhds hx,
      fun a ha => (ha (mem_range_self a)).elim⟩
  obtain ⟨O,hO,ho⟩ := hm
  refine ⟨O,mem_nhdsWithin_of_mem_nhds hO,fun a ha b hb => ?_⟩
  by_cases he : ∃ u v, d.into u = d.piece i a ∧ d.into v = d.piece i b
  · obtain ⟨u,v,hu,hv⟩ := he
    obtain ⟨z,rfl,rfl⟩ := d.coincidence _ _ _ hu
    obtain ⟨p,rfl,rfl⟩ := d.coincidence _ _ _ hv
    change _ = w (d.piece i (side z)) (d.piece i (side p))
    rw [← hu,← hv,hw]
    exact ho _ ha _ hb
  change k i a b = w (d.piece i a) (d.piece i b)
  unfold w
  rw [dif_neg he]
  change _ = v (d.weld.right (i,a)) (d.weld.right (i,b))
  simp only [v,d.weld.right_inj.extend_apply]
  rfl

end Attachment

end Slicing

end Parafree.Pro.Homology.Transport

end

