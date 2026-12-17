module

public import Parafree.ProRaw
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# The kernel-valued defect of an arbitrary family of lifts
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative Almost
open scoped MonoidAlgebra

variable {K G : Type u} [Group K] [Group G] {i : K →* G} {H : Subgroup G}
  {k : Type b} [CommRing k] {Y : Type v} [AddCommGroup Y] [Module k[K] Y]
  {T : Type w} [AddCommGroup T] [Module k[K] T]

variable (E : AffineImage i H)

theorem AffineImage.defect (f : Y →ₗ[k[K]] T)
    (w : E.V → Y) (c : K → Y)
    (hc : ∀ a b, c (a*b) = c a + unitVec k a • c b)
    (hw : ∀ a g, f (w (a • E.val g)) = f (c a) + unitVec k a • f (w (E.val g))) :
    ∃ d : K → E.V → f.ker, (∀ a b v, d (a*b) v = d a (b • v) + unitVec k a • d b v) ∧
      ∀ a g, (d a (E.val g)).val = w (a • E.val g) - (c a + unitVec k a • w (E.val g)) := by
  classical
  let d (a : K) (v : E.V) := w (a • v) - (c a + unitVec k a • w v)
  have he (a : K) (v : E.V) (h : v ∈ Set.range E.val) : d a v ∈ f.ker := by
    obtain ⟨g,rfl⟩ := h
    unfold d
    rw [LinearMap.mem_ker,map_sub,map_add,map_smul,hw,sub_self]
  let t (a : K) (v : E.V) : f.ker :=
    if h : v ∈ Set.range E.val then ⟨d a v,he a v h⟩ else 0
  refine ⟨t,?_,fun a g => congrArg Subtype.val
      (show t a (E.val g) = ⟨_,he a _ (Set.mem_range_self g)⟩ from dif_pos (Set.mem_range_self g))⟩
  intro a b v
  by_cases hv : v ∈ Set.range E.val
  · have hb := (E.in_image b v).mpr hv
    simp only [t,dif_pos hv,dif_pos hb]
    apply Subtype.ext
    change d (a*b) v = d a (b • v) + unitVec k a • d b v
    unfold d
    rw [hc,unitVec_mul,mul_smul,mul_smul,smul_sub,smul_add]
    abel
  have hb := mt (E.in_image b v).mp hv
  simp only [t,dif_neg hv,dif_neg hb,smul_zero,add_zero]

include E in
theorem AffineImage.lift [Countable K] [IsFreeGroup K]
    (hK : NoFiniteSubgroups K) (hr : ResiduallyP K 2)
    (hy : NoFixedVector k K Y) (f : Y →ₗ[k[K]] T) (hf : Function.Surjective f)
    (z : G → T) (he : ∀ g h, g⁻¹*h ∈ H → z g = z h)
    (hz : ∀ a g, z (i a*g) = z (i a) + unitVec k a • z g) :
    ∃ b : G → Y, (∀ g, f (b g) = z g) ∧ (∀ g h, g⁻¹*h ∈ H → b g = b h) ∧
      ∀ a g h, b (i a*g) - b (i a*h) = unitVec k a • (b g - b h) := by
  obtain ⟨w,hw⟩ := E.raw_lift f hf z he
  obtain ⟨c,hc,hc'⟩ := lift_free_cross f hf (fun a => z (i a))
    (fun a b => by rw [map_mul,hz])
  obtain ⟨d,hd,hd'⟩ := E.defect f w c hc'
    (fun a g => by rw [← E.move,hw,hw,hc,hz])
  obtain ⟨q,r,hq⟩ := straighten E.world hK hr (hy.sub f.ker) d hd
  let b (g : G) := w (E.val g) + (q (E.val g)).val
  have hb (a : K) (g : G) : b (i a*g) = (r a).val + c a + unitVec k a • b g := by
    have hh := congrArg Subtype.val (hq a (E.val g))
    change (q (a • E.val g)).val + (d a (E.val g)).val =
      (r a).val + unitVec k a • (q (E.val g)).val at hh
    rw [hd',← add_sub_assoc,sub_eq_iff_eq_add] at hh
    unfold b
    rw [E.move,add_comm,hh,smul_add]
    abel
  refine ⟨b,?_,?_,?_⟩
  · intro g
    simp only [b,map_add,hw,LinearMap.mem_ker.mp (q (E.val g)).property,add_zero]
  · intro g h hgh
    unfold b
    rw [(E.eq g h).mpr hgh]
  intro a g h
  rw [hb,hb,add_sub_add_left_eq_sub,smul_sub]

end Parafree.Pro
