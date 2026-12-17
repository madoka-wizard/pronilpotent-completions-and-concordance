module

public import Parafree.MagnusExact
import Lean.Elab.Tactic.Omega

/-!
# Transport to a single nilpotent quotient

No relation between the isomorphisms chosen at different levels is required.
-/

@[expose] public section

namespace Parafree.Magnus

universe u

open scoped commutatorElement

variable {G : Type u} [Group G] {r N n m : ℕ} {x y : G}

abbrev F (r : ℕ) := FreeGroup (Fin r)
abbrev Q (r N : ℕ) := F r ⧸ lowerCentral (F r) N

structure Level (G : Type u) [Group G] (r N : ℕ) where
  map : G →* Q r N
  surj : Function.Surjective map
  ker : map.ker = lowerCentral G N

theorem level_nonempty (h : IsParafree G r) (N : ℕ) : Nonempty (Level G r N) := by
  obtain ⟨e⟩ := h.2 N
  refine ⟨⟨e.toMonoidHom.comp (QuotientGroup.mk' _),
    e.surjective.comp (QuotientGroup.mk'_surjective _),?_⟩⟩
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← map_one e, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff _

def Depth (x : G) (n : ℕ) : Prop := x ∈ weight G n ∧ x ∉ lowerCentral G n

theorem Depth.pos (h : Depth x n) : 0 < n := by
  cases n with
  | zero => exact False.elim (h.2 (Subgroup.mem_top _))
  | succ n => exact Nat.succ_pos n

theorem exists_depth (h : IsParafree G r) (hx : x ≠ 1) : ∃ n : ℕ, Depth x n := by
  classical
  have hex : ∃ n : ℕ, x ∉ lowerCentral G n := by
    by_contra! hmem
    have hm := Subgroup.mem_iInf.mpr hmem
    rw [h.1,Subgroup.mem_bot] at hm
    exact hx hm
  let n := Nat.find hex
  have hn : x ∉ lowerCentral G n := Nat.find_spec hex
  have hp : n ≠ 0 := by
    rintro he
    rw [he] at hn
    exact hn (Subgroup.mem_top _)
  exact ⟨n,Classical.byContradiction fun hm => Nat.find_min hex (show n-1 < n by omega) hm,hn⟩

namespace Level

variable (E : Level G r N)

noncomputable def lift (g : G) : F r :=
  (QuotientGroup.mk'_surjective (lowerCentral (F r) N) (E.map g)).choose

theorem proj_lift (g : G) :
    QuotientGroup.mk' (lowerCentral (F r) N) (E.lift g) = E.map g :=
  (QuotientGroup.mk'_surjective _ _).choose_spec

theorem mem_lift (hi : n ≤ N) (x : G) :
    E.lift x ∈ lowerCentral (F r) n ↔ x ∈ lowerCentral G n := by
  let f := QuotientGroup.mk' (lowerCentral (F r) N)
  have h₁ : f.ker ≤ lowerCentral (F r) n := by
    rw [QuotientGroup.ker_mk']
    exact Subgroup.lowerCentralSeries_antitone ⊤ hi
  have h₂ : E.map.ker ≤ lowerCentral G n := by
    rw [E.ker]
    exact Subgroup.lowerCentralSeries_antitone ⊤ hi
  rw [← map_quotient_mem _ (QuotientGroup.mk'_surjective _) h₁, proj_lift,
    map_quotient_mem _ E.surj h₂]

theorem leads (hi : n ≤ N) (hx : Depth x n) :
    ∃ w : List (Fin r), w.length = n ∧ Leads (E.lift x) w := by
  apply leads_of_depth
  · exact (E.mem_lift (show n-1 ≤ N by omega) _).mpr hx.1
  · exact mt (E.mem_lift hi _).mp hx.2

theorem bracket_mem (hc : x*y = y*x) :
    ⁅E.lift x,E.lift y⁆ ∈ lowerCentral (F r) N := by
  rw [← QuotientGroup.ker_mk' (lowerCentral (F r) N), MonoidHom.mem_ker,
    map_commutatorElement, proj_lift, proj_lift, ← map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm.mpr hc, map_one]

theorem word_eq {a b : List (Fin r)} (hx : Leads (E.lift x) a)
    (hy : Leads (E.lift y) b) (hi : a.length+b.length ≤ N)
    (hc : x*y = y*x) : a = b :=
  hx.unique_of_comm hy (Subgroup.lowerCentralSeries_antitone ⊤ hi (E.bracket_mem hc))

theorem coeff_mul_lift {w : List (Fin r)} (hw : w.length ≤ N) (x y : G) :
    coeff (E.lift (x*y)) w = coeff (E.lift x * E.lift y) w := by
  apply coeff_eq_of_rel _ hw
  rw [← QuotientGroup.ker_mk' (lowerCentral (F r) N), MonoidHom.mem_ker,
    map_mul, map_inv, map_mul, proj_lift, proj_lift, proj_lift, map_mul, inv_mul_cancel]

theorem coeff_one_lift {w : List (Fin r)} (hw : w.length ≤ N) :
    coeff (E.lift 1) w = 0 :=
  deep_of_mem ((E.mem_lift le_rfl _).mpr (Subgroup.one_mem _)) w (by omega)

end Level

theorem depth_eq_of_comm (h : IsParafree G r) (hx : Depth x n) (hy : Depth y m)
    (hc : x*y = y*x) : n = m := by
  obtain ⟨E⟩ := level_nonempty h (n+m)
  obtain ⟨a,ha,h₁⟩ := E.leads (by omega) hx
  obtain ⟨b,hb,h₂⟩ := E.leads (by omega) hy
  rw [← ha,← hb,E.word_eq h₁ h₂ (by omega) hc]

end Parafree.Magnus
