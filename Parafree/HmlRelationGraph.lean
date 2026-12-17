module

public import Parafree.HmlWallGenerator

/-!
# Embedding any finite family of loops as pairwise disjoint graphs in a product
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Relations


variable {n : ℕ}

def radius (i : Fin n) : ℝ := ((i.val:ℝ) + 1)/(n + 1)

theorem radius_pos (i : Fin n) : 0 < radius i := by
  unfold radius
  positivity

theorem radius_lt (i : Fin n) : radius i < 1 := by
  rw [radius,div_lt_one (by positivity)]
  exact add_lt_add_left (by exact_mod_cast i.isLt) _

theorem radius_inj : Function.Injective (radius (n := n)) := by
  intro i j h
  have ht := (div_left_inj' (by positivity : (n:ℝ) + 1 ≠ 0)).mp h
  apply Fin.ext
  exact_mod_cast add_right_cancel ht

def offset (i : Fin n) (z : Wall) : D2 := ⟨radius i • z.2.val,by
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul,Real.norm_of_nonneg (radius_pos i).le,skin_norm,mul_one]
  exact (radius_lt i).le⟩

theorem offset_norm (i : Fin n) (z : Wall) : ‖(offset i z).val‖ = radius i := by
  change ‖radius i • z.2.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg (radius_pos i).le,skin_norm,mul_one]

theorem offset_inj (i : Fin n) : Function.Injective (offset i) := by
  intro z w he
  have h : radius i • z.2.val = radius i • w.2.val := congrArg Subtype.val he
  exact Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext (smul_right_injective _ (radius_pos i).ne' h))

variable {A : Type} [TopologicalSpace A] {o : A} (a : Fin n → Path o o)

def graph (z : Fin n × Wall) : A × D2 := (follow (a z.1) z.2,offset z.1 z.2)

theorem graph_continuous : Continuous (graph a) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  have h : Continuous (offset i) := by
    apply Continuous.subtype_mk
    exact (continuous_const (y := radius i)).smul (show Continuous (fun z : Wall => z.2.val) from continuous_subtype_val.comp continuous_snd)
  exact (follow (a i)).continuous.prodMk h

theorem graph_inj : Function.Injective (graph a) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  have h : offset i z = offset j w := (Prod.mk.inj he).2
  obtain rfl : i = j := radius_inj ((offset_norm _ _).symm.trans
    ((congrArg (fun x : D2 => ‖x.val‖) h).trans (offset_norm _ _)))
  exact Prod.ext rfl (offset_inj i h)

variable [T2Space A]

def disks : Attachment n (A × D2) Unit ℂ :=
  ⟨graph a,(graph_continuous a).isClosedEmbedding (graph_inj a)⟩

def bottom : C(A,A × D2) :=
  ⟨fun x => (x,center ℂ),continuous_id.prodMk continuous_const⟩

def includeOld : C(A,(disks a).Space) := (disks a).into.comp bottom

end Relations

end Slicing

end Parafree.Pro.Homology.Transport

end

