module

public import Parafree.ProRes
import Lean.Elab.Tactic.Omega

/-!
# Relative augmentation modules and their distinguished generators
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative
open scoped MonoidAlgebra

variable {G K : Type u} [Group G] [Group K] {i : K →* G} {k : Type b} [CommRing k]
  {H A : Subgroup G}

/-- The submodule kG I_A / kG I_H of the permutation module when H ≤ A.
The definition for arbitrary H,A always means the image. -/
def relImage (k : Type b) [CommRing k] (H A : Subgroup G) : Submodule k[G] (Perm k H) :=
  (ideal k A).map (ideal k H).mkQ

abbrev Rel (k : Type b) [CommRing k] (H : Subgroup G) := ↥(relImage k H ⊤)

def ontoRel (k : Type b) [CommRing k] (H A : Subgroup G) :
    ideal k A →ₗ[k[G]] relImage k H A :=
  ((ideal k H).mkQ.comp (ideal k A).subtype).codRestrict _
    (fun x => Submodule.mem_map.mpr ⟨_,x.property,rfl⟩)

theorem ontoRel_surj (k : Type b) [CommRing k] (H A : Subgroup G) :
    Function.Surjective (ontoRel k H A) := by
  intro x
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp x.property
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem ontoRel_zero (x : ideal k A) :
    ontoRel k H A x = 0 ↔ x.val ∈ ideal k H :=
  ⟨fun h => (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr h)⟩

def dr (k : Type b) [CommRing k] (H : Subgroup G) (g : G) : Rel k H :=
  ontoRel k H ⊤ (delta k ⊤ ⟨g,Subgroup.mem_top g⟩)

theorem dr_val (k : Type b) [CommRing k] (H : Subgroup G) (g : G) :
    (dr k H g).val = (ideal k H).mkQ (difference k g) := rfl

theorem dr_eq (k : Type b) [CommRing k] {g h : G} (hh : g⁻¹*h ∈ H) :
    dr k H g = dr k H h := by
  apply Subtype.ext
  rw [dr_val,dr_val,difference,difference,map_sub,map_sub]
  exact congrArg (· - (ideal k H).mkQ 1) (coset_eq k (QuotientGroup.eq.mpr hh))

theorem dr_mul (k : Type b) [CommRing k] (H : Subgroup G) (x y : G) :
    dr k H (x*y) = dr k H x + unitVec k x • dr k H y := by
  let a (g) : (⊤ : Subgroup G) := ⟨g,Subgroup.mem_top _⟩
  change ontoRel k H ⊤ (delta k ⊤ (a x * a y)) = _
  rw [delta_mul,map_add,map_smul]
  rfl

@[simp] theorem dr_one (k : Type b) [CommRing k] (H : Subgroup G) : dr k H 1 = 0 := by
  apply Subtype.ext
  rw [dr_val,difference,unitVec_one,sub_self,map_zero]
  rfl

theorem dr_zero (k : Type b) [CommRing k] {g : G} (hg : g ∈ H) : dr k H g = 0 :=
  (dr_eq k (show g⁻¹*1 ∈ H by simpa using H.inv_mem hg)).trans (dr_one _ _)

theorem dr_inj [Nontrivial k] {g h : G} (hh : dr k H g = dr k H h) : g⁻¹*h ∈ H := by
  have he := congrArg Subtype.val hh
  rw [dr_val,dr_val,difference,difference,map_sub,map_sub] at he
  have ha := sub_left_inj.mp he
  have hu := Relative.proj_zero k ((Submodule.Quotient.eq _).mp ha)
  rw [map_sub,proj_unitVec,proj_unitVec,sub_eq_zero] at hu
  by_contra hn
  have hne : (QuotientGroup.mk g : G ⧸ H) ≠ QuotientGroup.mk h :=
    fun e => hn (QuotientGroup.eq.mp e)
  have hz := DFunLike.congr_fun hu (QuotientGroup.mk g)
  simp [Finsupp.single_apply,hne,hne.symm] at hz

theorem dr_induction (P : Rel k H → Prop)
    (hd : ∀ g, P (dr k H g)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hn : ∀ x, P x → P (-x))
    (hs : ∀ (r : k) x, P x → P (r • x)) (x : Rel k H) : P x := by
  obtain ⟨y,rfl⟩ := ontoRel_surj k H ⊤ x
  suffices ∀ a : k[G], P (a • ontoRel k H ⊤ y) by simpa using this 1
  refine ideal_induction k (fun z : ideal k (⊤ : Subgroup G) =>
    ∀ a : k[G], P (a • ontoRel k H ⊤ z)) ?_ ?_ ?_ ?_ y
  · intro l a
    change P (a • dr k H l.val)
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      change P (unitVec k g • dr k H l.val)
      rw [eq_sub_of_add_eq' (dr_mul k H g l.val).symm,sub_eq_add_neg]
      exact ha _ _ (hd _) (hn _ (hd _))
    | add a b h₁ h₂ => rw [add_smul];exact ha _ _ h₁ h₂
    | smul r a h => rw [smul_assoc];exact hs _ _ h
  · intro a
    rw [map_zero,smul_zero]
    exact hz
  · intro a b h₁ h₂ r
    rw [map_add,smul_add]
    exact ha _ _ (h₁ _) (h₂ _)
  · intro r a h t
    rw [map_smul,← mul_smul]
    exact h _

end Parafree.Pro
