module

public import Parafree.LeftFractions
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-!
# A test for independence of distinct cosets over division closures
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


def hull (σ : G →* D) (H : Subgroup G) : Subfield D :=
  Subfield.closure (σ '' (H : Set G))

theorem in_hull {g : G} (hg : g ∈ H) : σ g ∈ hull σ H :=
  Subfield.subset_closure ⟨g,hg,rfl⟩

theorem hull_mono {J : Subgroup G} (h : H ≤ J) : hull σ H ≤ hull σ J :=
  Subfield.closure_mono (Set.image_mono h)

theorem act_ne_zero (σ : G →* D) (g : G) : σ g ≠ 0 :=
  (isUnit_iff_ne_zero.mp (IsUnit.map σ (Group.isUnit g)))

theorem act_inv (σ : G →* D) (g : G) : σ g⁻¹ = (σ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,inv_mul_cancel,map_one])

inductive Exterior (σ : G →* D) (H : Subgroup G) (S : Subring D) : D → Prop where
  | zero : Exterior σ H S 0
  | term {x : D} {g : G} : x ∈ S → g ∉ H → Exterior σ H S (x * σ g)
  | add {x y : D} : Exterior σ H S x → Exterior σ H S y → Exterior σ H S (x+y)

abbrev Outside (σ : G →* D) (H : Subgroup G) := Exterior σ H (hull σ H).toSubring

def Independent (σ : G →* D) (H : Subgroup G) : Prop :=
  ∀ x ∈ hull σ H, Outside σ H x → x = 0

theorem Exterior.scale {S : Subring D} (h : Exterior σ H S x) (hy : y ∈ S) :
    Exterior σ H S (y*x) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | term hz hg => rw [← mul_assoc];exact .term (S.mul_mem hy hz) hg
  | add _ _ h₁ h₂ => rw [mul_add];exact .add h₁ h₂

theorem Exterior.neg {S : Subring D} (h : Exterior σ H S x) :
    Exterior σ H S (-x) := by
  simpa using h.scale (S.neg_mem S.one_mem)

theorem Exterior.sum {I : Type w} {S : Subring D} {F : Finset I} {f : I → D}
    (h : ∀ i ∈ F, Exterior σ H S (f i)) : Exterior σ H S (∑ i ∈ F, f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Exterior.clear {S : Subring D} (ho : LeftOre S)
    (hs : ∀ x ∈ hull σ H, Left S x) (h : Outside σ H x) :
    ∃ b ∈ S, b ≠ 0 ∧ Exterior σ H S (b*x) := by
  induction h with
  | zero => exact ⟨1,S.one_mem,one_ne_zero,by rw [mul_zero];exact .zero⟩
  | @term a g ha hg =>
    obtain ⟨b,hb,hb',hu⟩ := hs a ha
    exact ⟨b,hb,hb',by rw [← mul_assoc];exact .term hu hg⟩
  | add _ _ ih ih' =>
    obtain ⟨a,ha,ha',hax⟩ := ih
    obtain ⟨b,hb,hb',hby⟩ := ih'
    obtain ⟨c,hc,hc',⟨u,hu,heu⟩,v,hv,hev⟩ := ho.common ha ha' hb hb'
    refine ⟨c,hc,hc',?_⟩
    rw [mul_add]
    apply Exterior.add
    · rw [heu,mul_assoc]
      exact hax.scale hu
    rw [hev,mul_assoc]
    exact hby.scale hv

theorem independent_of_clearing {S : Subring D} (ho : LeftOre S)
    (hs : ∀ x ∈ hull σ H, Left S x)
    (hp : ∀ x ∈ S, Exterior σ H S x → x = 0) : Independent σ H := by
  intro x hx h
  obtain ⟨a,ha,ha',hax⟩ := hs x hx
  obtain ⟨b,hb,hb',hby⟩ := h.clear ho hs
  obtain ⟨c,_,hc',⟨u,hu,heu⟩,v,hv,hev⟩ := ho.common ha ha' hb hb'
  apply (mul_eq_zero.mp (hp (c*x) ?_ ?_)).resolve_left hc'
  · rw [heu,mul_assoc];exact S.mul_mem hu hax
  rw [hev,mul_assoc];exact hby.scale hv

end Parafree.Fractions
