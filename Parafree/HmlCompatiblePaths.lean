module

public import Parafree.HmlCollapsedPieces

/-!
# Choosing compatible path classes on a central piece and disjoint attached pieces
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


variable {S : Set Y} {o : Y} {α : Type} {T : α → Set Y}

def Coherent (r : ∀ y, Path o y) (V : Set Y) : Prop :=
  ∀ x y : Y, ∀ p : Path x y, (∀ t, p t ∈ V) → Good r p

def BasedIn (S V : Set Y) {x : Y} (p : Path o x) : Prop :=
  ∃ z : Y, ∃ a : Path o z, ∃ b : Path z x,
    (∀ t, a t ∈ S) ∧ (∀ t, b t ∈ V) ∧ mk p = mk (a.trans b)

theorem based_inside {x : Y} {p : Path o x} (hp : ∀ t, p t ∈ S)
    {V : Set Y} (hx : x ∈ V) : BasedIn S V p := by
  refine ⟨x,p,Path.refl x,hp,fun _ => hx,?_⟩
  rw [mk_trans,mk_refl,trans_refl]

theorem coherent_side {V : Set Y} (hs : Collapsed S) (hv : Collapsed V)
    (hc : IsPathConnected (S ∩ V)) (r : ∀ y, Path o y)
    (hr : ∀ y ∈ V, BasedIn S V (r y)) : Coherent r V := by
  intro x y p hp
  obtain ⟨a,u,v,hu,hv',hx⟩ := hr x (p.source ▸ hp 0)
  obtain ⟨b,w,s,hw,hs',hy⟩ := hr y (p.target ▸ hp 1)
  obtain ⟨l,hl⟩ := hc.joinedIn a ⟨u.target ▸ hu 1,v.source ▸ hv' 0⟩ b
    ⟨w.target ▸ hw 1,s.source ▸ hs' 0⟩
  have h₁ := hs.unique (u.trans l) w (in_trans hu fun t => (hl t).1) hw
  have h₂ := hv.unique (v.trans p) (l.trans s) (in_trans hv' hp) (in_trans (fun t => (hl t).2) hs')
  unfold Good
  rw [hx,hy,mk_trans,trans_assoc,← mk_trans,h₂,mk_trans,← trans_assoc,← mk_trans,h₁,mk_trans]

theorem compatible (ho : o ∈ S) (hs : IsPathConnected S) (hc : Collapsed S)
    (ht : ∀ i, IsPathConnected (T i)) (hd : ∀ i, Collapsed (T i))
    (hi : ∀ i, IsPathConnected (S ∩ T i))
    (hu : ∀ i j x, x ∈ T i → x ∈ T j → i = j)
    (cover : ∀ y, y ∈ S ∨ ∃ i, y ∈ T i) :
    ∃ r : ∀ y, Path o y, Coherent r S ∧ ∀ i, Coherent r (T i) := by
  have pick (y : Y) : ∃ a : Path o y, (y ∈ S → ∀ t, a t ∈ S) ∧
      ∀ i, y ∈ T i → BasedIn S (T i) a := by
    by_cases hy : y ∈ S
    · obtain ⟨p,hp⟩ := hs.joinedIn o ho y hy
      exact ⟨p,fun _ => hp,fun _ h => based_inside hp h⟩
    obtain ⟨i,h⟩ := (cover y).resolve_left hy
    obtain ⟨x,hx⟩ := (hi i).nonempty
    obtain ⟨u,hu₀⟩ := hs.joinedIn o ho _ hx.1
    obtain ⟨v,hv⟩ := (ht i).joinedIn _ hx.2 _ h
    refine ⟨u.trans v,fun h' => (hy h').elim,fun j hj => ?_⟩
    obtain rfl := hu i j y h hj
    exact ⟨x,u,v,hu₀,hv,rfl⟩
  choose r hr hk using pick
  refine ⟨r,?_,fun i => coherent_side hc (hd i) (hi i) r (fun y h => hk y i h)⟩
  intro x y p hp
  unfold Good
  rw [← mk_trans]
  exact hc.unique _ _ (in_trans (hr x (p.source ▸ hp 0)) hp) (hr y (p.target ▸ hp 1))

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

