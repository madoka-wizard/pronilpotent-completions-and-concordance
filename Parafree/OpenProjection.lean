module

public import Parafree.FiniteDenominator
import Lean.Elab.Tactic.Omega

/-!
# Projection along the other cosets of a finite index subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}

namespace Independent

variable (hi : Independent σ H)

def Pick (σ : G →* D) (H : Subgroup G) (x y : D) : Prop :=
  y ∈ hull σ H ∧ Outside σ H (x-y)

theorem Pick.unique {z : D} (h : Pick σ H x y) (k : Pick σ H x z)
    (hi : Independent σ H) : y = z := by
  apply sub_eq_zero.mp
  apply hi _ (sub_mem h.1 k.1)
  have he := Exterior.add h.2.neg k.2
  rwa [neg_sub,sub_add_sub_cancel] at he

theorem Pick.add {v w : D} (h : Pick σ H x v) (k : Pick σ H y w) :
    Pick σ H (x+y) (v+w) := by
  refine ⟨add_mem h.1 k.1,?_⟩
  rw [add_sub_add_comm]
  exact h.2.add k.2

theorem pick_poly (h : Poly σ H ⊤ x) : ∃ y, Pick σ H x y := by
  induction h with
  | zero => exact ⟨0,zero_mem _,by rw [sub_zero];exact .zero⟩
  | @single t a _ ha =>
    by_cases ht : t ∈ H
    · exact ⟨_,mul_mem ha (in_hull ht),by rw [sub_self];exact .zero⟩
    exact ⟨0,zero_mem _,by rw [sub_zero];exact .term ha ht⟩
  | add _ _ h k =>
    obtain ⟨v,hv⟩ := h
    obtain ⟨w,hw⟩ := k
    exact ⟨_,hv.add hw⟩

open scoped Classical in
def proj (σ : G →* D) (H : Subgroup G) (x : D) : D :=
  if h : ∃ y, Pick σ H x y then Classical.choose h else 0

variable [H.Normal] [H.FiniteIndex]

theorem proj_spec (H : Subgroup G) [H.Normal] [H.FiniteIndex] (h : x ∈ hull σ ⊤) :
    Pick σ H x (proj σ H x) := by
  have he := pick_poly (finite_hull H h)
  rw [proj,dif_pos he]
  exact Classical.choose_spec _

theorem proj_mem (H : Subgroup G) [H.Normal] [H.FiniteIndex] (h : x ∈ hull σ ⊤) :
    proj σ H x ∈ hull σ H := (proj_spec H h).1

include hi

theorem proj_inside (h : x ∈ hull σ H) : proj σ H x = x :=
  (proj_spec H (hull_mono le_top h)).unique ⟨h,by rw [sub_self];exact .zero⟩ hi

theorem proj_zero : proj σ H 0 = 0 := hi.proj_inside (zero_mem _)

theorem proj_add (hx : x ∈ hull σ ⊤) (hy : y ∈ hull σ ⊤) :
    proj σ H (x+y) = proj σ H x + proj σ H y :=
  (proj_spec H (add_mem hx hy)).unique ((proj_spec H hx).add (proj_spec H hy)) hi

theorem proj_mul_left (hx : x ∈ hull σ ⊤) (hy : y ∈ hull σ H) :
    proj σ H (y*x) = y*proj σ H x := by
  have h := proj_spec H hx
  refine (proj_spec H (mul_mem (hull_mono le_top hy) hx)).unique ⟨mul_mem hy h.1,?_⟩ hi
  rw [← mul_sub]
  exact h.2.scale hy

theorem proj_mul_right (hx : x ∈ hull σ ⊤) (hy : y ∈ hull σ H) :
    proj σ H (x*y) = proj σ H x*y := by
  have h := proj_spec H hx
  refine (proj_spec H (mul_mem hx (hull_mono le_top hy))).unique ⟨mul_mem h.1 hy,?_⟩ hi
  rw [← sub_mul]
  exact h.2.right hy

theorem proj_single {g : G} (hg : g ∉ H) (hx : x ∈ hull σ H) :
    proj σ H (x*σ g) = 0 := by
  apply (proj_spec H (mul_mem (hull_mono le_top hx) (in_hull (Subgroup.mem_top g)))).unique _ hi
  exact ⟨zero_mem _,by rw [sub_zero];exact .term hx hg⟩

end Independent

end Parafree.Fractions
