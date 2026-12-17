module

public import Parafree.HmlFConsequences

/-!
# The converse of Theorem F(i) in the simplicial exterior model

We allow any finite sequence of triangulated strips between two loops.
The ambient maps are tested by relative chain exactness in low degrees.
No invariance of Milnor numbers or of longitudes is assumed.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Orr.Diagram

open Revised Kan Kan.Cells Kan.Edge Revised.Vogel

variable {X Y W : Shape} {α β : Type} [LinearOrder α] [LinearOrder β]

/-- Two triangles with a common diagonal. The other two sides
traverse the same basing path. -/
def Strip (W : Shape) (e f : W.obj 1) : Prop :=
  ∃ a b : W.obj 2, W.omitAt 2 a = e ∧ W.omitAt 0 b = f ∧
    W.omitAt 0 a = W.omitAt 2 b ∧ W.omitAt 1 a = W.omitAt 1 b

theorem strip_conjugate {e f : W.obj 1} (h : Strip W e f) :
    ∃ g : Fundamental W, loop e = g * loop f * g⁻¹ := by
  obtain ⟨a,b,rfl,rfl,hs,hd⟩ := h
  refine ⟨loop (W.omitAt 0 a),?_⟩
  rw [eq_mul_inv_iff_mul_eq,SphereFilling.loop_triangle,hd,hs,SphereFilling.loop_triangle]

theorem annulus_conjugate {e f : W.obj 1} (h : Relation.ReflTransGen (Strip W) e f) :
    ∃ g : Fundamental W, loop e = g * loop f * g⁻¹ := by
  induction h with
  | refl => exact ⟨1,by rw [one_mul,inv_one,mul_one]⟩
  | tail _ h ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := strip_conjugate h
    exact ⟨s*t,by rw [hs,ht,mul_inv_rev]; simp only [mul_assoc]⟩

structure Marking (D : Diagram α) (X : Shape) where
  filling : Attaching α circle X
  identify : D.presentation.GroupOf ≃* Fundamental X
  longitude (i : α) : identify (D.presentation.longitude i) = Edge.longitude filling i

def Marking.edge {D : Diagram α} (M : D.Marking X) (i : α) : X.obj 1 :=
  M.filling.boundary i (flag 0) (flag 1)

def Marking.into {D : Diagram α} (M : D.Marking X) (p : X.Map W) :
    D.presentation.GroupOf →* Fundamental W :=
  (πmap p.loops).comp M.identify.toMonoidHom

theorem Marking.into_stages {D : Diagram α} (M : D.Marking X) {p : X.Map W}
    (h : Low p.loops) : Stages (M.into p) := by
  have he : Stages M.identify.toMonoidHom :=
    stages_of_epimorphism M.identify.surjective
      (((MonoidHom.ker_eq_bot_iff _).mpr M.identify.injective).le.trans bot_le)
  exact (Low.stages h).composite he

theorem Marking.read {D : Diagram α} (M : D.Marking X) (p : X.Map W) (i : α) :
    M.into p (D.presentation.longitude i) = loop (p.atLevel 1 (M.edge i)) := by
  change πmap p.loops (M.identify _) = _
  rw [M.longitude,Edge.longitude,Edge.slope,loop,πmap_apply,p.loops_letter]
  rfl

variable [Finite α] [Finite β] {D : Diagram α} {E : Diagram β}

/-- Inclusion of exteriors in a simplicial cobordism. It suffices to
give the annuli on the preferred longitude edges. -/
theorem annulus_invariance (M : D.Marking X) (N : E.Marking Y)
    (p : X.Map W) (r : Y.Map W) (hp : Low p.loops) (hr : Low r.loops)
    (e : α ≃ β) (ha : ∀ i, Relation.ReflTransGen (Strip W)
      (p.atLevel 1 (M.edge i)) (r.atLevel 1 (N.edge (e i)))) :
    D.presentation.Vanishing ↔ E.presentation.Vanishing := by
  rw [D.presentation.vanishing_iff,E.presentation.vanishing_iff]
  have ht (i : α) : D.presentation.longitude i ∈ Revised.residual D.presentation.GroupOf ↔
      E.presentation.longitude (e i) ∈ Revised.residual E.presentation.GroupOf := by
    rw [residual_iff_of_stages (M.into_stages hp),residual_iff_of_stages (N.into_stages hr),
      M.read,N.read]
    exact residual_conjugate (annulus_conjugate (ha i))
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (ht i).mp (h i)
  exact fun h i => (ht i).mpr (h _)

variable {m n : ℕ}

/-- The implication from a sublink, relative chains and strips all the
way to the executable result and the universal class of Orr. -/
theorem of_sublink_exteriors (D : Diagram (Fin m)) (J : Diagram (Fin n))
    (P : Fin n → Prop) [DecidablePred P] (hJ : J.HomologyBoundary)
    (M : D.Marking X) (N : (J.sublink P).Marking Y)
    (p : X.Map W) (r : Y.Map W) (hp : Low p.loops) (hr : Low r.loops)
    (e : Fin m ≃ Subtype P) (ha : ∀ i, Relation.ReflTransGen (Strip W)
      (p.atLevel 1 (M.edge i)) (r.atLevel 1 (N.edge (e i)))) :
    D.decideMilnor = true ∧ ∃ h : D.presentation.Vanishing,
      D.presentation.universalClass h = 0 := by
  have h := (annulus_invariance M N p r hp hr e ha).mpr
    (J.sublink_vanishing P (J.boundary_vanishing hJ))
  exact ⟨D.decideMilnor_spec.mpr h,h,D.universal_orr h⟩

end Parafree.Pro.Homology.Orr.Diagram

end
