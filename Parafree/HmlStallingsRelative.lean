module

public import Parafree.HmlRelativePrimitive
public import Parafree.HmlStallingsCochran

/-!
# Integral Stallings comparison with no restriction on torsion

The section defect calculation follows HmlStallingsCochran.lean.
The relative primitive also fixes the prescribed lift on F.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.Stallings

open CategoryTheory Orr

variable {F G : Type} [Group F] [Group G] {j : F →* G}

/-- Fill the square with left map j and right map any central epimorphism. -/
theorem relative_lift (h₁ : IsIso (inducedH j 1)) (h₂ : Epi (inducedH j 2))
    {Q V : Type} [Group Q] [Group V]
    (q : Q →* V) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center Q)
    (f : G →* V) (u : F →* Q) (hu : ∀ x, q (u x) = f (j x)) :
    ∃ t : G →* Q, (∀ x, q (t x) = f x) ∧ ∀ x, t (j x) = u x := by
  let Z := q.ker
  let _ : CommGroup Z :=
    { __ := Z.toGroup
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val) }
  choose s hs using fun x => hq (f x)
  have hm (x y : G) : s x * s y * (s (x*y))⁻¹ ∈ Z := by
    change q _ = 1
    rw [map_mul,map_inv,map_mul,hs,hs,hs,map_mul,mul_inv_cancel]
  let d (x y : G) : Z := ⟨_,hm x y⟩
  have hd (x y : G) : (d x y).val * s (x*y) = s x * s y := inv_mul_cancel_right _ _
  let c (x y : G) := Additive.ofMul (d x y)
  have he (x y z : G) : d x y * d (x*y) z = d y z * d x (y*z) := by
    apply Subtype.ext
    apply mul_right_cancel (b := s (x*y*z))
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc (d x y).val,hd,
      ← mul_assoc,hd,mul_assoc (d y z).val,mul_assoc x y z,hd,← mul_assoc (d y z).val,
      ← Subgroup.mem_center_iff.mp (hc (d y z).property) (s x),mul_assoc (s x) (d y z).val,hd,mul_assoc]
  have hc' : Surface.Closed c := by
    intro x y z
    have hh : c x y + c (x*y) z = c y z + c x (y*z) := by
      exact congrArg Additive.ofMul (he x y z)
    calc
      _ = (c y z + c x (y*z)) - (c x y + c (x*y) z) := by abel
      _ = 0 := by rw [hh,sub_self]
  let w (x : F) : Z := ⟨s (j x) * (u x)⁻¹,by
    change q _ = 1
    rw [map_mul,map_inv,hs,hu,mul_inv_cancel]⟩
  have hw (x : F) : (w x).val * u x = s (j x) := inv_mul_cancel_right _ _
  have hp (x y : F) : w x * w y = d (j x) (j y) * w (x*y) := by
    apply Subtype.ext
    apply mul_right_cancel (b := u (x*y))
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc (d _ _).val,hw,map_mul j,hd,
      map_mul u,← mul_assoc, mul_assoc (w x).val,
      ← Subgroup.mem_center_iff.mp (hc (w y).property) (u x),← mul_assoc,hw,mul_assoc,hw]
  let b₀ (x : F) := Additive.ofMul (w x)
  have hb₀ (x y : F) : c (j x) (j y) = b₀ y - b₀ (x*y) + b₀ x := by
    have hh : b₀ x + b₀ y = c (j x) (j y) + b₀ (x*y) := congrArg Additive.ofMul (hp x y)
    calc
      _ = b₀ x + b₀ y - b₀ (x*y) := by rw [hh,add_sub_cancel_right]
      _ = _ := by abel
  obtain ⟨b,hb,hfix⟩ := Relative.primitive h₁ h₂ hc' hb₀
  let a (x : G) := (b x).toMul
  have ha (x y : G) : a x * a y = d x y * a (x*y) := by
    apply Additive.ofMul.injective
    change b x + b y = c x y + b (x*y)
    rw [hb]
    abel
  let t : G →* Q := MonoidHom.mk' (fun x => (a x).val⁻¹ * s x) (by
    intro x y
    have hcent (v : Q) : v * (a y).val⁻¹ = (a y).val⁻¹ * v :=
      Subgroup.mem_center_iff.mp ((Subgroup.center Q).inv_mem (hc (a y).property)) v
    rw [mul_assoc (a x).val⁻¹ (s x),← mul_assoc (s x),hcent,
      mul_assoc (a y).val⁻¹,← mul_assoc,← hd]
    have hm' : (a x).val⁻¹ * (a y).val⁻¹ * (d x y).val = (a (x*y)).val⁻¹ := by
      rw [← mul_inv_rev,Subgroup.mem_center_iff.mp (hc (a x).property) (a y).val,
        ← Subgroup.coe_mul,ha,Subgroup.coe_mul,mul_inv_rev,inv_mul_cancel_right]
    rw [← mul_assoc,hm'])
  refine ⟨t,?_,?_⟩
  · intro x
    change q ((a x).val⁻¹ * s x) = f x
    rw [map_mul,map_inv,show q (a x).val = 1 from (a x).property,inv_one,one_mul,hs]
  · intro x
    have ha' : a (j x) = w x := congrArg Additive.toMul (hfix x)
    change (a (j x)).val⁻¹ * s (j x) = u x
    rw [ha',inv_mul_eq_iff_eq_mul,hw]

/-- A marked inverse exists on every nilpotent quotient. -/
theorem marked_inverse (h₁ : IsIso (inducedH j 1)) (h₂ : Epi (inducedH j 2))
    (n : ℕ) : ∃ t : G →* Stage F n, ∀ x, t (j x) = quot F n x := by
  induction n with
  | zero =>
    exact ⟨1,fun x => (Wirtinger.quot_zero x).symm⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    let q := down F (Nat.le_succ n)
    have hc : q.ker ≤ Subgroup.center (Stage F (n+1)) := by
      unfold q
      rw [stage_down_ker]
      intro x hx
      exact Subgroup.mem_center_iff.mpr fun y => (central_last (nil_stage _ _) hx y).symm.eq
    obtain ⟨t,_,ht⟩ := relative_lift h₁ h₂ q (stage_down_surjective F _) hc f (quot F (n+1))
      (fun x => (hf x).symm)
    exact ⟨t,ht⟩

/-- Integral Stallings theorem. The degree-two hypothesis is surjectivity. -/
theorem compare_epi (j : F →* G) (h₁ : IsIso (inducedH j 1))
    (h₂ : Epi (inducedH j 2)) : Stages j := by
  have hj : Acyclic.Full j := by
    intro x
    obtain ⟨a,ha⟩ := (ab_iso j h₁).2 (Abelianization.of x)
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator F) a
    exact ⟨b,ha⟩
  intro n
  obtain ⟨t,ht⟩ := marked_inverse h₁ h₂ n
  have h : (onStage j n).comp t = quot G n := hj.nil_ext
    (fun a => by rw [MonoidHom.comp_apply,ht,onStage_quot]) (nil_stage G n)
  constructor
  · intro x y heq
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F n) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F n) y
    have he' : quot G n (j a) = quot G n (j b) := heq
    have hk : (quot G n).ker ≤ t.ker := by
      rw [quot,QuotientGroup.ker_mk']
      exact lowerCentral_le_ker _ (nil_stage _ _)
    exact (ht a).symm.trans ((eq_on_fibers hk he').trans (ht b))
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) y
    exact ⟨t x,DFunLike.congr_fun h x⟩

end Parafree.Pro.Homology.Revised.Stallings

end
