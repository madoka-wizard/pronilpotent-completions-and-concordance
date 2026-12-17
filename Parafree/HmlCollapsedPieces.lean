module

public import Parafree.HmlPathPropagation

/-!
# Paths in a piece whose loops die in the ambient space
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


def Collapsed (S : Set Y) : Prop :=
  ∀ x : Y, ∀ p : Path x x, (∀ t, p t ∈ S) → cls p = 1

theorem in_trans {S : Set Y} {x y z : Y} {p : Path x y} {q : Path y z}
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (t : I) : p.trans q t ∈ S := by
  rw [Path.trans_apply]
  split
  · exact hp _
  exact hq _

theorem Collapsed.unique {S : Set Y} (h : Collapsed S) {x y : Y} (p q : Path x y)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : mk p = mk q := by
  have he : mk (p.trans q.symm) = Path.Homotopic.Quotient.refl x :=
    h _ _ (in_trans hp (fun t => hq _))
  rw [mk_trans,mk_symm] at he
  have ht := congrArg (fun a => a.trans (mk q)) he
  change ((mk p).trans (mk q).symm).trans (mk q) = _ at ht
  rw [trans_assoc,symm_trans,trans_refl] at ht
  exact ht.trans (refl_trans _)

variable {A : Type} [TopologicalSpace A]

theorem collapsed_image (f : C(A,Y)) (hf : IsEmbedding f)
    (h : ∀ x, ∀ g : FundamentalGroup A x, FundamentalGroup.map f x g = 1) :
    Collapsed (range f) := by
  intro y p hp
  have hy := hp 0
  rw [p.source] at hy
  obtain ⟨x,rfl⟩ := hy
  choose q hq using hp
  have hc : Continuous q := hf.continuous_iff.mpr (by
    rw [show (⇑f ∘ q) = p from funext hq]
    exact p.continuous)
  let u : Path x x := ⟨⟨q,hc⟩,hf.injective ((hq 0).trans p.source),
    hf.injective ((hq 1).trans p.target)⟩
  have he : u.map f.continuous = p := Path.ext (funext hq)
  rw [← he]
  exact h _ (cls u)

theorem killed_image [PathConnectedSpace A] (f : C(A,Y)) (hf : IsEmbedding f) (a : A)
    (ha : ∀ g : FundamentalGroup A a, FundamentalGroup.map f a g = 1) :
    Collapsed (range f) := by
  apply collapsed_image f hf
  intro x g
  let w := PathConnectedSpace.somePath a x
  obtain ⟨v,rfl⟩ := (shift w).surjective g
  rw [← natural,ha,map_one]

theorem connected_range [PathConnectedSpace A] (f : A → Y) (hf : Continuous f) :
    IsPathConnected (range f) := by
  rw [← image_univ]
  exact isPathConnected_univ.image hf

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

