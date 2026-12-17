module

public import Parafree.HmlGeometricHBL

/-!
# Deleting geometric components carries every deep parallel to a deep parallel
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing

variable {m n : ℕ} {L : CircleLink m} {J : CircleLink n}

/-- Sublinks inherit the open normal coordinates of the retained components. -/
structure Sublink (L : CircleLink m) (J : CircleLink n) where
  label : Fin m ↪ Fin n
  inherits (i) : L.e i = J.e (label i)

namespace Sublink

variable (s : Sublink L J)

include s in
theorem exterior : J.outside planeRadii ⊆ L.outside planeRadii := by
  intro x hx ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  rw [Framing.block,s.inherits i] at hi
  exact hx (mem_iUnion.mpr ⟨_,hi⟩)

def forget : C(Exterior J,Exterior L) := incl s.exterior

theorem wall (i : Fin m) :
    s.forget.comp ((disks J).wall (s.label i)) = (disks L).wall i := by
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  change J.e (s.label i) (y.2.val,y.1) = L.e i (y.2.val,y.1)
  rw [s.inherits]

include s in
theorem deep (h : Deep J) : Deep L := by
  intro i x
  obtain ⟨a,ha,hk⟩ := h (s.label i) x
  refine ⟨a,ha,?_⟩
  rw [← s.wall i,pi_comp,MonoidHom.comp_apply]
  exact map_residual _ hk

include s in
theorem of_hbl (h : HomologyBoundary J) : Deep L :=
  s.deep (deep_hbl J h)

end Sublink

end CircleLink

end Parafree.Pro.Homology.Transport

end

