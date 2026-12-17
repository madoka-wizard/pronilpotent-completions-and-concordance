module

public import Parafree.BandStep
import Lean.Elab.Tactic.Omega

/-!
# Refinement of the intersections along positive translates
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {a d : D} {m : ℕ}

open Factor

variable {g j : G}

theorem Banded.refine_step (h : Banded α U) (hg : g ∈ band α U (n+1))
    (hn : returnGroup α U (n+1) g ≠ ⊥) :
    ∃ b ∈ band α U n, returnGroup α U (n+1) g ≤ returnGroup α U n b := by
  obtain ⟨S,_,hs,_,hT,hE⟩ := h n
  let J := (band α U n).map α.toMonoidHom
  have hj : J ≤ band α U (n+1) := le_sup_right
  have hw : U.map α.toMonoidHom ≤ step α U := le_sup_right
  have hi {x : G} (hx : x ∈ U) : (α ^ (n+1)) x ∈ J := by
    rw [pow_succ',MulAut.mul_apply]
    exact Subgroup.mem_map.mpr ⟨_,pow_in_band hx α n,rfl⟩
  obtain ⟨z,hz,hz'⟩ := some_nontrivial hn
  obtain ⟨hz,hz''⟩ := in_return.mp hz
  have hne : (α ^ (n+1)) z ≠ 1 :=
    fun e => hz' ((α ^ (n+1)).injective (e.trans (map_one _).symm))
  obtain ⟨a,ha,c,hc,hg'⟩ := gate hT hE hw (hs.translate α) hj hg (hi hz) hne (le_step hz'')
  obtain ⟨b,hb,hb'⟩ := Subgroup.mem_map.mp hc
  change α b = c at hb'
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := in_return.mp hx
  have hm : c * (α ^ (n+1)) x * c⁻¹ ∈ step α U := by
    have hh := (step α U).mul_mem
      ((step α U).mul_mem ((step α U).inv_mem ha) (le_step hx')) ha
    rw [hg'] at hh
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hh
  have hj' : c * (α ^ (n+1)) x * c⁻¹ ∈ J :=
    J.mul_mem (J.mul_mem hc (hi hx)) (J.inv_mem hc)
  have he := meet hT hE hw (hs.translate α) (show _ ∈ step α U ⊓ J from ⟨hm,hj'⟩)
  obtain ⟨u,hu,hu'⟩ := Subgroup.mem_map.mp he
  rw [← hb',pow_succ',MulAut.mul_apply] at hu'
  rw [in_return]
  refine ⟨hx,?_⟩
  have h' : u = b * (α ^ n) x * b⁻¹ := α.injective (by rw [map_mul,map_mul,map_inv];exact hu')
  exact h' ▸ hu

theorem Banded.refine_le (h : Banded α U) (hg : g ∈ band α U n)
    (hn : returnGroup α U n g ≠ ⊥) (hm : m ≤ n) :
    ∃ b ∈ band α U m, returnGroup α U n g ≤ returnGroup α U m b := by
  induction n,hm using Nat.le_induction generalizing g with
  | base => exact ⟨g,hg,le_rfl⟩
  | succ n _ ih =>
    obtain ⟨a,ha,hle⟩ := h.refine_step hg hn
    obtain ⟨b,hb,h'⟩ := ih ha (fun e => hn (bot_unique (e ▸ hle)))
    exact ⟨b,hb,hle.trans h'⟩

end Parafree.Coherence
