module

public import Parafree.RightExterior
public import Parafree.Transversal
public import Parafree.AugmentLift
import Lean.Elab.Tactic.Omega

/-!
# Inducing a crossed homomorphism without normality of the subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G}


open Dehn.Extension

variable (H : Subgroup G)

noncomputable def leg (g : G) (t : G ⧸ H) : H :=
  ⟨(repr H (g • t))⁻¹ * (g * repr H t),QuotientGroup.eq.mp (by
    rw [mk_repr]
    change g • t = g • (QuotientGroup.mk (repr H t) : G ⧸ H)
    rw [mk_repr])⟩

theorem leg_mul (g h : G) (t : G ⧸ H) :
    leg H (g*h) t = leg H g (h • t) * leg H h t := by
  apply Subtype.ext
  simp [leg,mul_smul,mul_assoc]

theorem start_fixed (g : H) : g.val • start H = start H := by
  change (QuotientGroup.mk (g.val*1) : G ⧸ H) = QuotientGroup.mk 1
  apply QuotientGroup.eq.mpr
  simp

theorem leg_start (g : H) : leg H g.val (start H) = g := by
  apply Subtype.ext
  simp [leg,start_fixed]

variable (σ : G →* D) (d : H → D)

noncomputable def contribution (g : G) (t : G ⧸ H) : D :=
  σ (repr H (g • t)) * d (leg H g t)

theorem contribution_mul (hd : Cross (σ.comp H.subtype) d)
    (g h : G) (t : G ⧸ H) : contribution H σ d (g*h) t =
    contribution H σ d g (h • t) + σ g * contribution H σ d h t := by
  unfold contribution
  rw [leg_mul,hd,mul_smul,mul_add,MonoidHom.comp_apply]
  congr 1
  rw [← mul_assoc,← map_mul]
  simp [leg,map_mul,mul_assoc]

variable [H.FiniteIndex]

theorem induce (hd : Cross (σ.comp H.subtype) d)
    (hs : ∀ g, d g ∈ hull σ H) :
    ∃ b : G → D, Cross σ b ∧ ∀ g : H, Outside σ H (b g.val - d g) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let c := contribution H σ d
  let b (g : G) := ∑ t, c g t
  refine ⟨b,?_,?_⟩
  · intro g h
    change (∑ t, contribution H σ d (g*h) t) = _ + _ * _
    simp only [contribution_mul H σ d hd,Finset.sum_add_distrib,← Finset.mul_sum]
    exact congrArg (· + σ g * b h) (Equiv.sum_comp (MulAction.toPerm h) (contribution H σ d g))
  intro g
  have he : c g.val (start H) = d g := by
    simp [c,contribution,start_fixed,leg_start]
  have hsum : b g.val - d g =
      ∑ t ∈ Finset.univ.erase (start H), c g.val t := by
    rw [sub_eq_iff_eq_add,← he,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [hsum]
  refine Exterior.sum ?_
  intro t ht
  have hh : repr H (g.val • t) ∉ H := by
    intro hmem
    have e : g.val • t = g.val • start H := by
      rw [start_fixed,← mk_repr H (g.val • t)]
      apply QuotientGroup.eq.mpr
      simpa using H.inv_mem hmem
    exact (Finset.mem_erase.mp ht).1 (MulAction.injective g.val e)
  have ho : Outside σ H (σ (repr H (g.val • t))) := by
    rw [← one_mul (σ _)]
    exact .term (one_mem _) hh
  exact ho.right (hs _)

theorem separate_induced {x y : H} (hi : Independent σ H)
    (hd : Cross (σ.comp H.subtype) d) (hs : ∀ g, d g ∈ hull σ H)
    (hx : d x = 0) (hy : d y ≠ 0) :
    ∃ b : G → D, Cross σ b ∧
      b y.val ≠ (σ y.val - 1) * (σ x.val - 1)⁻¹ * b x.val := by
  obtain ⟨b,hb,ho⟩ := induce H σ d hd hs
  refine ⟨b,hb,fun h => hy (hi _ (hs y) ?_)⟩
  have h₁ := ho x
  rw [hx,sub_zero] at h₁
  have h₂ : (σ y.val - 1) * (σ x.val - 1)⁻¹ ∈ hull σ H :=
    mul_mem (sub_mem (in_hull y.property) (one_mem _))
      (inv_mem (sub_mem (in_hull x.property) (one_mem _)))
  have h₃ : Outside σ H (b y.val) := by rw [h];exact h₁.scale h₂
  simpa using Exterior.add (ho y).neg h₃

end Parafree.Fractions
