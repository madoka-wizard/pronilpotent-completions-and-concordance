module

public import Parafree.HmlCochainDescent

/-!
# Extension of the original transport with pointwise agreement on the old space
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


theorem adjust_side {g : (T × UnitDisk E) → (T × UnitDisk E) → G}
    {l : (T × Skin E) → (T × Skin E) → G}
    {a : T × Skin E → G} (hg : Flat univ g)
    (h : Gauge univ (fun x y => g (side x) (side y)) l a) :
    ∃ k, Flat univ k ∧ Agree univ (fun x y => k (side x) (side y)) l := by
  let b := Function.extend side a 1
  have hb (z : T × Skin E) : b (side z) = a z := side_closed.injective.extend_apply _ _ _
  let k (x y) := b x * g x y * (b y)⁻¹
  have he : Gauge univ g k b := by
    intro x _
    exact ⟨univ,univ_mem,fun y _ z _ => by simp only [k,inv_mul_cancel_right]⟩
  refine ⟨k,he.flat hg (fun x => by simp [k,hg.diag]),?_⟩
  intro x hx
  obtain ⟨O,hO,ho⟩ := h x hx
  refine ⟨O,hO,fun y hy z hz => ?_⟩
  change b (side y) * g (side y) (side z) * (b (side z))⁻¹ = l y z
  rw [hb,hb,show a y * g (side y) (side z) = l y z * a z from ho y hy z hz,
    mul_inv_cancel_right]

variable [NormedSpace ℝ E] [T2Space X]

theorem extend_flat (hf : Flat univ f)
    (h : ∀ i, ∃ g a, Flat univ g ∧
      Gauge univ (fun x y => g (side x) (side y)) (fun x y => f (d.wall i x) (d.wall i y)) a) :
    ∃ w : d.Space → d.Space → G, Flat univ w ∧ ∀ x y, w (d.into x) (d.into y) = f x y := by
  choose g a hg ha using h
  choose k hk he using fun i => adjust_side (hg i) (ha i)
  obtain ⟨w,hw,ht⟩ := d.paste k he
  let v (x y : d.Space) := w (d.push x) (d.push y)
  have hl : Near univ (Law v) := by
    intro x _
    rw [nhdsWithin_univ]
    obtain ⟨O,hO,h | ⟨i,h⟩⟩ := d.moves x
    · have ht : Flat univ (fun x y => w (d.into x) (d.into y)) := by
        rwa [show (fun x y => w (d.into x) (d.into y)) = f from funext fun x => funext (hw x)]
      exact local_pull (f := w) d.weld.emb_left.isEmbedding ht d.push hO h
    exact local_pull (f := w) (d.piece_emb i) (same_law (hk i) (ht i)) d.push hO h
  refine ⟨v,⟨fun x => ?_,hl⟩,hw⟩
  obtain ⟨O,hO,ho⟩ := hl x (mem_univ _)
  rw [nhdsWithin_univ] at hO
  have hx := mem_of_mem_nhds hO
  exact mul_left_cancel ((ho _ hx _ hx _ hx).trans (mul_one _).symm)

end Attachment

end Slicing

end Parafree.Pro.Homology.Transport

end

