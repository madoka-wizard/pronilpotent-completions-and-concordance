module

public import Parafree.Shorten
public import Parafree.Linear

/-!
# Integral linearity of virtually compact special groups
-/

@[expose] public section

namespace Parafree

universe u v w

namespace Special

variable {α V : Type u} {C : Complex α V} {G H : Type v} [Group G] [Group H]
  {D : Type w} [Group D] {a : Weight α V G} {b : Weight α V D}

def post (a : Weight α V G) (f : G →* H) : Weight α V H :=
  fun x d y => f (a x d y)

theorem Flat.postcomp (h : Flat C a) (f : G →* H) : Flat C (post a f) where
  reverse hx := by rw [post, post, ← map_mul, h.reverse hx, map_one]
  square he he' ha hr hr' := by
    simp only [post, ← map_mul, h.square he he' ha hr hr']

variable {x y : V} {g : G} {t : D} {n : ℕ}

theorem Walk.mapLeft (p : Walk C a b x y g t n) (f : G →* H) :
    Walk C (post a f) b x y (f g) t n := by
  induction p with
  | nil v => rw [map_one]; exact .nil v
  | cons h _ ih => rw [map_mul]; exact .cons h ih

theorem Walk.mapBoth (p : Walk C a a x y g g n) (f : G →* H) :
    Walk C (post a f) (post a f) x y (f g) (f g) n := by
  suffices hh : ∀ {x y g t n}, Walk C a a x y g t n →
      Walk C (post a f) (post a f) x y (f g) (f t) n from hh p
  intro x y g t n hp
  induction hp with
  | nil v => rw [map_one]; exact .nil v
  | cons h _ ih => rw [map_mul, map_mul]; exact .cons h ih

def Model.transport {G H : Type u} [Group G] [Group H] (M : Model G α V) (e : G ≃* H) :
    Model H α V where
  space := M.space
  root := M.root
  mark := post M.mark e.toMonoidHom
  flat := M.flat.postcomp _
  connected y := by
    obtain ⟨g,n,p⟩ := M.connected y
    exact ⟨_,_,p.mapBoth e.toMonoidHom⟩
  generates h := by
    obtain ⟨g,rfl⟩ := e.surjective h
    obtain ⟨n,p⟩ := M.generates g
    exact ⟨n,p.mapBoth e.toMonoidHom⟩
  universal D _ b hb := by
    obtain ⟨f,hf⟩ := M.universal D b hb
    refine ⟨f.comp e.symm.toMonoidHom, ?_⟩
    intro g t n p
    have q := p.mapLeft e.symm.toMonoidHom
    have he : post (post M.mark e.toMonoidHom) e.symm.toMonoidHom = M.mark := by
      funext x d y
      exact e.symm_apply_apply _
    rw [he] at q
    exact hf q

end Special

variable {G H : Type u} [Group G] [Group H]

theorem CompactSpecial.of_equiv (h : CompactSpecial G) (e : G ≃* H) : CompactSpecial H := by
  obtain ⟨α,V,ha,hv,⟨M⟩⟩ := h
  exact ⟨α,V,ha,hv,⟨M.transport e⟩⟩

theorem CompactSpecial.integrallyLinear (h : CompactSpecial G) : IntegrallyLinear G := by
  obtain ⟨α,V,ha,hv,⟨M⟩⟩ := h
  obtain ⟨f,hf⟩ := M.faithful
  exact matrix_of_faithful ((Units.coeHom _).comp f) (Units.val_injective.comp hf)

theorem CompactSpecial.virtually (h : CompactSpecial G) : VirtuallyCompactSpecial G :=
  ⟨⊤,inferInstance,h.of_equiv Subgroup.topEquiv.symm⟩

theorem VirtuallyCompactSpecial.integrallyLinear (h : VirtuallyCompactSpecial G) :
    IntegrallyLinear G := by
  obtain ⟨H,hi,hs⟩ := h
  exact hs.integrallyLinear.of_finiteIndex

theorem VirtuallyCompactSpecial.of_finiteIndex {L : Subgroup G} [L.FiniteIndex]
    (h : VirtuallyCompactSpecial L) : VirtuallyCompactSpecial G := by
  obtain ⟨S,hS,hc⟩ := h
  refine ⟨S.map L.subtype, ?_, hc.of_equiv (S.equivMapOfInjective _ L.subtype_injective)⟩
  rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
  exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite

end Parafree
