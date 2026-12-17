module

public import Parafree.HmlIcoOrder
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Parafree.HmlIcoPresentation
public import Parafree.HmlStallingsCochran
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The four permutations in the five-letter quotient
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

open Equiv

/-- Labels 1 through 5 in the paper have indices 0 through 4 in Lean. -/
abbrev Rot := Perm (Fin 5)
def rx : Rot := swap 0 2 * swap 0 3
def ry : Rot := swap 0 4 * swap 0 3 * swap 0 2 * swap 0 1

theorem rot_cube : rx^3 = ry^5 := by apply Equiv.ext; decide
theorem rot_twist : rx^3 = (rx*ry)^2 := by apply Equiv.ext; decide
theorem rot_five : ry^5 = 1 := by apply Equiv.ext; decide

def project : A →* Rot := lift rx ry rot_cube rot_twist

theorem project_x : project x = rx := by simp [project]
theorem project_y : project y = ry := by simp [project]

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem project_a3 : project a3 = swap 0 2 * swap 0 1 := by
  simp only [a3,map_mul,project_x,project_y]
  apply Equiv.ext
  decide

theorem project_b3 : project b3 = swap 2 4 * swap 2 3 := by
  simp only [b3,map_mul,project_x,project_y]
  apply Equiv.ext
  decide

theorem project_a5 : project a5 = swap 0 4 * swap 0 3 * swap 0 2 * swap 0 1 := by
  simp only [a5,map_mul,project_x,project_y]
  apply Equiv.ext
  decide

theorem project_b5 : project b5 = swap 0 2 * swap 0 3 * swap 0 4 * swap 0 1 := by
  simp only [b5,map_mul,project_x,project_y]
  apply Equiv.ext
  decide

theorem centralizer (i : Fin 12) (h : project (w i) * ry = ry * project (w i)) :
    i = 0 := by
  have H (j : Fin 12) (hj : j ≠ 0) :
      ∃ k, (project (w j) * ry) k ≠ (ry * project (w j)) k := by
    fin_cases j
    · exact (hj rfl).elim
    all_goals simp only [w,map_mul,project_x,project_y]
    all_goals decide
  by_contra hn
  obtain ⟨k,hk⟩ := H i hn
  exact hk (congrArg (fun r : Rot => r k) h)

theorem ker_project (g : A) : project g = 1 ↔ g = 1 ∨ g = y^5 := by
  constructor
  · obtain ⟨⟨i,k⟩,rfl⟩ := equiv.symm.surjective g
    change project (y^k.val * w i) = 1 → _
    intro h
    rw [map_mul,map_pow,project_y] at h
    have hu : project (w i) = (ry^k.val)⁻¹ := eq_inv_of_mul_eq_one_right h
    have hi := centralizer i (by rw [hu]; exact ((Commute.refl ry).pow_left _).inv_left)
    subst i
    change y^k.val * 1 = 1 ∨ y^k.val * 1 = y^5
    change ry^k.val * project 1 = 1 at h
    rw [map_one,mul_one] at h
    have hh : ∀ l : Fin 10, (ry^l.val) 0 = 0 → l.val = 0 ∨ l.val = 5 := by decide
    rcases hh k (congrArg (fun r : Rot => r 0) h) with h0|h5
    · exact .inl (by rw [h0,pow_zero,mul_one])
    exact .inr (by rw [h5,mul_one])
  rintro (rfl|rfl)
  · exact map_one _
  rw [map_pow,project_y,rot_five]

end Parafree.Pro.Homology.Revised.Ico

end

/-!
## Double cover of the alternating group on five letters
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

open Equiv

theorem minus_one : y^5 ≠ 1 := by
  intro h
  have he := orderOf_dvd_of_pow_eq_one h
  rw [y_order] at he
  exact (by decide : ¬10 ∣ 5) he

theorem kernel_card : Nat.card project.ker = 2 := by
  let t : Bool → project.ker := fun b =>
    if b then ⟨y^5,(ker_project _).mpr (.inr rfl)⟩ else 1
  have ht : Function.Bijective t := by
    constructor
    · intro a b h
      have hh := congrArg Subtype.val h
      cases a <;> cases b <;> first | rfl | (simp [t,minus_one,Ne.symm minus_one] at hh)
    intro u
    rcases (ker_project u.val).mp u.property with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    exact ⟨true,Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective t ht),Nat.card_eq_fintype_card]
  decide

theorem onto : project.range = alternatingGroup (Fin 5) := by
  have he : project.range ≤ alternatingGroup (Fin 5) := by
    rintro _ ⟨v,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (DFunLike.congr_fun (perfect (Perm.sign.comp project)) v)
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup project.ker
  rw [order,kernel_card,Nat.card_congr (QuotientGroup.quotientKerEquivRange project).toEquiv] at hc
  have h5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  exact Subgroup.eq_of_le_of_card_ge he (by rw [h5];omega)

theorem double_cover : Nat.card A = 120 ∧ project.range = alternatingGroup (Fin 5) ∧
    Nat.card project.ker = 2 ∧ project.ker ≤ Subgroup.center A := by
  refine ⟨order,onto,kernel_card,fun a ha => ?_⟩
  rcases (ker_project a).mp ha with rfl|rfl
  · exact (Subgroup.center A).one_mem
  exact Subgroup.mem_center_iff.mpr fun g => (central g).symm.eq

end Parafree.Pro.Homology.Revised.Ico

end

/-!
## Every central extension of the binary icosahedral group splits
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

variable {D V : Type} [Group D] [Group V] {p : D →* V}

theorem correct (u v t s : D) (ht : ∀ a, Commute a t) (hs : ∀ a, Commute a s)
    (hu : v^5 = u^3 * (t^3 * s)) (hv : (u*v)^2 = u^3 * t) :
    (u * (t * s^2))^3 = (v*s)^5 ∧
    (u * (t * s^2))^3 = (u * (t * s^2) * (v*s))^2 := by
  have hc : ∀ a, Commute a (t * s^2) :=
    fun a => (ht a).mul_right ((hs a).pow_right _)
  have he : (u * (t * s^2))^3 = u^3 * (t^3 * s^6) := by
    rw [(hc u).mul_pow,((hs t).pow_right 2).mul_pow,← pow_mul]
  constructor
  · rw [he,(hs v).mul_pow,hu,mul_assoc,mul_assoc,← pow_succ']
  have hx : u * (t * s^2) * (v*s) = u*v * (t * s^3) := by
    rw [mul_assoc,← mul_assoc (t*s^2),(hc v).symm.eq,mul_assoc v,mul_assoc t,
      ← pow_succ,← mul_assoc]
  rw [he,hx,((ht (u*v)).mul_right ((hs (u*v)).pow_right 3)).mul_pow,hv,
    ((hs t).pow_right 3).mul_pow,← pow_mul,mul_assoc,← mul_assoc t,
    ← pow_succ' t]

theorem lifts : Stallings.Lifts A := by
  intro D V _ _ p hp hc f
  obtain ⟨u,hu⟩ := hp (f x)
  obtain ⟨v,hv⟩ := hp (f y)
  let t := (u^3)⁻¹ * (u*v)^2
  let r := (u^3)⁻¹ * v^5
  let s := (t^3)⁻¹ * r
  have ht : t ∈ p.ker := by
    unfold t
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,map_pow,map_mul,
      hu,hv,← map_pow,← map_mul,← map_pow,twist,inv_mul_cancel]
  have hr : r ∈ p.ker := by
    unfold r
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,map_pow,hu,hv,
      ← map_pow,← map_pow,cube,inv_mul_cancel]
  have hs : s ∈ p.ker := p.ker.mul_mem (p.ker.inv_mem (p.ker.pow_mem ht 3)) hr
  have ht' : ∀ a, Commute a t := fun a => Subgroup.mem_center_iff.mp (hc ht) a
  have hs' : ∀ a, Commute a s := fun a => Subgroup.mem_center_iff.mp (hc hs) a
  obtain ⟨a,b⟩ := correct u v t s ht' hs' (by
    unfold s
    rw [mul_inv_cancel_left]
    exact (mul_inv_cancel_left _ _).symm) (mul_inv_cancel_left _ _).symm
  refine ⟨lift _ _ a b,hom_ext ?_ ?_⟩
  · rw [MonoidHom.comp_apply,lift_x,map_mul,map_mul,map_pow,MonoidHom.mem_ker.mp ht,
      MonoidHom.mem_ker.mp hs,one_pow,mul_one,mul_one,hu]
  rw [MonoidHom.comp_apply,lift_y,map_mul,MonoidHom.mem_ker.mp hs,mul_one,hv]

end Parafree.Pro.Homology.Revised.Ico

end
