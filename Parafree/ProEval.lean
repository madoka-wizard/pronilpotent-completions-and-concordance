module

public import Parafree.ProCosets
import Lean.Elab.Tactic.Omega

/-!
# The universal mapping property after restriction to a subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative
open scoped MonoidAlgebra

variable {G K : Type u} [Group G] [Group K] {i : K →* G} {k : Type b} [CommRing k]
  {H A : Subgroup G}

def rd (k : Type b) [CommRing k] (i : K →* G) (H : Subgroup G) (x : G) : Res k i (Rel k H) :=
  Res.of k i (dr k H x)

theorem rd_eq (k : Type b) [CommRing k] (i : K →* G) {g h : G} (hg : g⁻¹*h ∈ H) :
    rd k i H g = rd k i H h := congrArg (Res.of k i) (dr_eq k hg)

@[simp] theorem rd_one (k : Type b) [CommRing k] (i : K →* G) (H : Subgroup G) :
    rd k i H 1 = 0 := by rw [rd,dr_one,map_zero]

theorem rd_mul (k : Type b) [CommRing k] (i : K →* G) (H : Subgroup G) (a : K) (g : G) :
    rd k i H (i a*g) = rd k i H (i a) + unitVec k a • rd k i H g := by
  rw [rd,dr_mul,map_add,rd,rd,Res.vec]

variable {Y : Type v} [AddCommGroup Y] [Module k[K] Y]

theorem rd_ext {f g : Res k i (Rel k H) →ₗ[k[K]] Y}
    (h : ∀ a, f (rd k i H a) = g (rd k i H a)) : f = g := by
  apply LinearMap.ext
  intro t
  obtain ⟨x,rfl⟩ := Res.of_onto k i t
  refine dr_induction (fun z => f (Res.of k i z) = g (Res.of k i z)) h ?_ ?_ ?_ ?_ x
  · rw [map_zero,map_zero,map_zero]
  · intro a b ha hb
    rw [map_add,map_add,map_add,ha,hb]
  · intro a ha
    rw [map_neg,map_neg,map_neg,ha]
  intro r a ha
  rw [← IsScalarTower.algebraMap_smul k[G],← Res.cast,map_smul,map_smul,ha]

theorem coeff_comm (a : k[K]) (r : k) (y : Y) :
    a • algebraMap k k[K] r • y = algebraMap k k[K] r • a • y := by
  rw [← mul_smul,← mul_smul,Algebra.commutes r a]

theorem lift_rd (i : K →* G) (H : Subgroup G) (b : G → Y)
    (he : ∀ g h, g⁻¹*h ∈ H → b g = b h)
    (hm : ∀ a g h, b (i a*g) - b (i a*h) = unitVec k a • (b g - b h)) :
    ∃ l : Res k i (Rel k H) →ₗ[k[K]] Y, ∀ g, l (rd k i H g) = b g - b 1 := by
  let _ : Module k Y := Module.compHom Y (algebraMap k k[K])
  let d := drEval k H b
  let f := d.toAddMonoidHom.comp (Res.of k i).symm.toAddMonoidHom
  have hc (r : k) (a : Rel k H) : d (r • a) = algebraMap k k[K] r • d a := map_smul d _ _
  have hs (r : k) (x : Res k i (Rel k H)) :
      f (algebraMap k k[K] r • x) = algebraMap k k[K] r • f x := by
    obtain ⟨x,rfl⟩ := Res.of_onto k i x
    rw [Res.cast,IsScalarTower.algebraMap_smul]
    exact hc r x
  have hu (a : K) (x : Res k i (Rel k H)) :
      f (unitVec k a • x) = unitVec k a • f x := by
    obtain ⟨x,rfl⟩ := Res.of_onto k i x
    rw [Res.vec]
    refine dr_induction (fun z => d (unitVec k (i a) • z) = unitVec k a • d z)
      ?_ ?_ ?_ ?_ ?_ x
    · intro g
      rw [eq_sub_of_add_eq' (dr_mul k H (i a) g).symm,map_sub]
      change drEval k H b _ - drEval k H b _ = _ • drEval k H b _
      rw [drEval_apply b he,drEval_apply b he,drEval_apply b he,sub_sub_sub_cancel_right]
      simpa only [mul_one] using hm a g 1
    · simp
    · intro g h hg hh
      rw [smul_add,map_add,map_add,smul_add,hg,hh]
    · intro g hg
      rw [smul_neg,map_neg,map_neg,smul_neg,hg]
    intro r g hg
    rw [smul_comm,hc,hc,hg,coeff_comm]
  exact ⟨⟨f,check_units f hu hs⟩,fun g => drEval_apply b he g⟩

end Parafree.Pro
