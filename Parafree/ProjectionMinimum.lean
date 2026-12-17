module

public import Parafree.ProjectionDetection
public import Parafree.LayerOrder
import Lean.Elab.Tactic.Omega

/-!
# Well-ordering by successive minima of Hahn supports
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

variable (s : Bool)

theorem minimum (hx : x ∈ hull M.act ⊤) {S : Set G} (hne : S.Nonempty)
    (hs : ∀ g ∈ S, P.part s m g x ≠ 0) :
    ∃ t ∈ S, ∀ g ∈ S, ¬ T.Up s m (t*g⁻¹) := by
  suffices hh : ∀ j ≤ m, ∃ t ∈ S, ∀ g ∈ S, ¬ T.Up s j (t*g⁻¹) from hh m le_rfl
  intro j hj
  induction j with
  | zero =>
    obtain ⟨t,ht⟩ := hne
    exact ⟨t,ht,fun _ _ ⟨_,hi,_⟩ => (Nat.not_lt_zero _ hi)⟩
  | succ j ih =>
    obtain ⟨t,ht,hmin⟩ := ih (Nat.le_of_succ_le hj)
    let U := {g | g ∈ S ∧ g*t⁻¹ ∈ T.N j}
    let A := P.axis j s
    let d (g : G) := A.deg (g*t⁻¹)
    let X := A.exp (P.trace s j (x*M.act t⁻¹))
    have hw : (d '' U).IsWF := by
      apply X.isPWO_support.isWF.mono
      rintro _ ⟨g,⟨hg,hgt⟩,rfl⟩
      exact (X.mem_support _).mpr (P.before s hj hgt hx (hs g hg))
    have hu : U.Nonempty := ⟨t,ht,by rw [mul_inv_cancel];exact one_mem _⟩
    have hu' := hu.image d
    obtain ⟨a,⟨ha,hat⟩,he⟩ := hw.min_mem hu'
    refine ⟨a,ha,fun b hb h => ?_⟩
    obtain ⟨k,hk,hmem,hpos⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|rfl
    · apply hmin _ hb
      apply Tower.Up.transfer (a := a*b⁻¹) ⟨_,hl,hmem,hpos⟩
      rwa [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]
    have hbt : b*t⁻¹ ∈ T.N k := by
      have hh := (T.N k).mul_mem ((T.N k).inv_mem hmem) hat
      rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at hh
    have hle : d a ≤ d b := he.symm ▸ hw.min_le hu' (Set.mem_image_of_mem d (show b ∈ U from ⟨hb,hbt⟩))
    have hlt : 0 < A.deg (a*b⁻¹) := hpos
    have hh : A.deg (a*b⁻¹) = d a - d b := by
      have h₁ := A.prod _ hat _ ((T.N k).inv_mem hbt)
      rw [A.toLayer.inv hbt,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at h₁
      exact h₁.trans (sub_eq_add_neg _ _).symm
    rw [hh] at hlt
    exact (not_lt_of_ge hle) (sub_pos.mp hlt)

end System

end Parafree.Fractions
