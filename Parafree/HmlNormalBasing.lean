module

public import Parafree.HmlHandleSequence

/-!
# Normal subgroups and arbitrary choices of paths to free loops
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {X : Type} [TopologicalSpace X] {x y z : X}

open Path.Homotopic.Quotient in
theorem compose_shift (q : Path y z) (r : Path x y) (a : FundamentalGroup X x) :
    shift q (shift r a) = shift (r.trans q) a := by
  obtain ⟨p,rfl⟩ := cls_surj a
  rw [shift_loop,shift_loop,shift_loop,Path.trans_symm]
  unfold cls
  simp only [mk_trans,trans_assoc]

theorem shift_conjugate (r : Path x x) (a : FundamentalGroup X x) :
    shift r a = cls r * a * (cls r)⁻¹ := by
  obtain ⟨p,rfl⟩ := cls_surj a
  rw [shift_loop]
  unfold cls
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  rfl

open Path.Homotopic.Quotient in
theorem annulus_shift {p : Path x x} {q : Path y y} (h : Annulus p q) :
    ∃ r : Path x y, shift r (cls p) = cls q := by
  obtain ⟨v,hv⟩ := h.square
  refine ⟨v,?_⟩
  have h' := Path.Homotopic.Quotient.eq.mpr hv
  rw [mk_trans,mk_trans] at h'
  rw [shift_loop]
  unfold cls
  rw [mk_trans,mk_trans,mk_symm,h',← trans_assoc,symm_trans,refl_trans]

theorem shift_normal (H : Subgroup (FundamentalGroup X x)) [hH : H.Normal]
    (r : Path x x) (a : FundamentalGroup X x) : shift r a ∈ H ↔ a ∈ H := by
  rw [shift_conjugate]
  constructor
  · intro h
    have h' := hH.conj_mem _ h (cls r)⁻¹
    rw [inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one] at h'
    exact h'
  exact fun h => hH.conj_mem _ h _

theorem parallel_normal (H : Subgroup (FundamentalGroup X x)) [H.Normal]
    {p : Path x x} {q : Path y y} {u : Path z z}
    (h : Annulus p q) (k : Annulus q u) (s : Path z x) :
    shift s (cls u) ∈ H ↔ cls p ∈ H := by
  obtain ⟨a,ha⟩ := annulus_shift h
  obtain ⟨b,hb⟩ := annulus_shift k
  rw [← hb,← ha,compose_shift,compose_shift,shift_normal]

end Handle

end Parafree.Pro.Homology.Transport

end

