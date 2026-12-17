module

public import Parafree.HmlJacobi
public import Parafree.ProTests
import Lean.Elab.Tactic.Omega

/-!
# Binary choices of compatible two-handle relations
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Family

open scoped commutatorElement

abbrev Two := FreeGroup Bool
abbrev letters : Bool → Two := FreeGroup.of
abbrev order : List Bool := [false,true]

theorem two_generates : Generates order letters := by
  refine ⟨by decide,?_⟩
  have he : {i | i ∈ order} = Set.univ := by ext b; cases b <;> simp [order]
  rw [he,Set.image_univ]
  exact FreeGroup.closure_range_of _

abbrev Trial (n : ℕ) :=
  {u : Bool → Two // quot Two (n+1) (brackets order letters u) = 1}

variable {n : ℕ}

theorem correct (u : Trial n) :
    ∃ c : Bool → Two, (∀ i, c i ∈ lowerCentral Two n) ∧
      quot Two (n+2) (brackets order letters (fun i => u.val i * c i)) = 1 := by
  simpa only [map_one] using two_generates.improve (x := 1) (n := n) (u := u.val)
    (u.property.trans (map_one _).symm)

theorem lift_twist (h : 2 ∣ n) :
    ∃ c : Bool → Two, (∀ i, c i ∈ lowerCentral Two n) ∧
      c false = iterBracket (letters false) (letters true) n ∧
      quot Two (n+2) (brackets order letters c) = 1 := by
  let q := quot Two (n+2)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨z,hz,he⟩ := compensate (nil_stage Two (n+2)) (q (letters false)) (q (letters true)) h
  obtain ⟨w,hw,hw'⟩ := Subgroup.mem_map.mp (show z ∈ (lowerCentral Two n).map q by
    rw [Magnus.map_lower q hq]; exact hz)
  let c : Bool → Two := fun i => if i then w else iterBracket (letters false) (letters true) n
  refine ⟨c,fun i => ?_,rfl,?_⟩
  · cases i
    · exact iter_depth _ _ _
    · exact hw
  change q (⁅letters false,iterBracket (letters false) (letters true) n⁆ *
    (⁅letters true,w⁆ * 1)) = 1
  rw [mul_one,map_mul,map_commutatorElement,map_commutatorElement,hw',iter_map,he]

/-- At each even depth there is one binary choice. -/
def twist (n : ℕ) (bit : Bool) : Bool → Two :=
  if h : 2 ∣ n ∧ bit = true then (lift_twist h.1).choose else fun _ => 1

theorem twist_spec (n : ℕ) (bit : Bool) :
    (∀ i, twist n bit i ∈ lowerCentral Two n) ∧
      quot Two (n+2) (brackets order letters (twist n bit)) = 1 := by
  unfold twist
  split
  · next h => exact ⟨(lift_twist h.1).choose_spec.1,(lift_twist h.1).choose_spec.2.2⟩
  · exact ⟨fun _ => Subgroup.one_mem _,by rw [brackets_one,map_one]⟩

theorem twist_on (h : 2 ∣ n) :
    twist n true false = iterBracket (letters false) (letters true) n := by
  rw [twist,dif_pos ⟨h,rfl⟩]
  exact (lift_twist h).choose_spec.2.1

theorem twist_off (n : ℕ) (bit : Bool) (h : ¬ (2 ∣ n ∧ bit = true)) :
    twist n bit = fun _ => 1 := dif_neg h

def advance (u : Trial n) (bit : Bool) : Trial (n+1) := by
  let v : Bool → Two := fun i => u.val i * (correct u).choose i
  let w := twist n bit
  refine ⟨fun i => v i * w i,?_⟩
  let q := quot Two (n+2)
  change q (brackets order letters (fun i => v i * w i)) = 1
  rw [brackets_map,show q ∘ (fun i => v i * w i) =
    (fun i => (q ∘ v) i * (q ∘ w) i) from funext (fun i => map_mul q _ _),
    brackets_update (nil_stage Two (n+2)) order _ (q ∘ v) (q ∘ w)
      (fun i => lower_map q _ ((twist_spec n bit).1 i)),
    ← brackets_map,← brackets_map,(correct u).choose_spec.2,(twist_spec n bit).2,one_mul]

theorem advance_stable (u : Trial n) (bit : Bool) (i : Bool) :
    quot Two n (u.val i) = quot Two n ((advance u bit).val i) := by
  change _ = quot Two n (u.val i * (correct u).choose i * twist n bit i)
  rw [map_mul,map_mul,quot_eq_one.mpr ((correct u).choose_spec.1 i),
    quot_eq_one.mpr ((twist_spec n bit).1 i),mul_one,mul_one]

abbrev Bits := ℕ → Bool

/-- The correction depends only on the current words. -/
def along (s : Bits) : (t : ℕ) → Trial (2+t)
  | 0 => ⟨fun _ => 1,by rw [brackets_one,map_one]⟩
  | t+1 => advance (along s t) (s (t/2))

theorem limit_exists (s : Bits) (i : Bool) :
    ∃ u : P Bool, ∀ t j, j ≤ 2+t → proj Two j u = quot Two j ((along s t).val i) :=
  converge (n := 2) (fun t => (along s t).val i) (fun t => advance_stable (along s t) (s (t/2)) i)

def pair (s : Bits) (i : Bool) : P Bool := (limit_exists s i).choose

theorem pair_proj (s : Bits) (i : Bool) (t j : ℕ) (h : j ≤ 2+t) :
    proj Two j (pair s i) = quot Two j ((along s t).val i) :=
  (limit_exists s i).choose_spec t j h

theorem pair_initial (s : Bits) (i : Bool) : proj Two 2 (pair s i) = 1 := by
  rw [pair_proj s i 0 _ le_rfl]
  exact map_one _

abbrev letter (i : Bool) : P Bool := unit Two (letters i)

theorem relation (s : Bits) : ⁅letter false,pair s false⁆ * ⁅letter true,pair s true⁆ = 1 := by
  suffices brackets order (unit Two ∘ letters) (pair s) = 1 by
    simpa only [order,brackets_cons,brackets_nil,mul_one,Function.comp_apply] using this
  refine coord_ext fun j => ?_
  have h : j ≤ 2+j+1 := by omega
  rw [brackets_map,show proj Two j ∘ pair s = quot Two j ∘ (along s j).val from
    funext (fun i => pair_proj s i j j (by omega)),
    show proj Two j ∘ (unit Two ∘ letters) = quot Two j ∘ letters from rfl,← brackets_map,
    ← down_quot h,(along s j).property,map_one,map_one]

end Parafree.Pro.Homology.Family
