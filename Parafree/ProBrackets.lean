module

public import Parafree.ProFunctor
public import Parafree.CommutatorWeights
import Lean.Elab.Tactic.Omega

/-!
# Products of commutators and corrections in a central layer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

open scoped commutatorElement

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {ι : Type w} {n m : ℕ}

theorem nil_stage (G : Type u) [Group G] (i : ℕ) :
    lowerCentral (Stage G i) i = ⊥ := by
  rw [← Magnus.map_lower (quot G i) (QuotientGroup.mk'_surjective _) i,
    Subgroup.map_eq_bot_iff,quot,QuotientGroup.ker_mk']

theorem quot_eq_one {x : G} : quot G n x = 1 ↔ x ∈ lowerCentral G n :=
  QuotientGroup.eq_one_iff _

theorem proj_mem {x : Completion G} (h : proj G n x = 1) (hm : n ≤ m) :
    proj G m x ∈ lowerCentral (Stage G m) n := by
  obtain ⟨g,hg⟩ := approx x m
  rw [hg _ hm] at h
  rw [hg m le_rfl]
  exact lower_map _ _ (quot_eq_one.mp h)

theorem central_last (hn : lowerCentral Q (n+1) = ⊥)
    {x : Q} (hx : x ∈ lowerCentral Q n) (y : Q) : Commute x y := by
  have h : ⁅x,y⁆ ∈ lowerCentral Q (n+1) :=
    Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
  rw [hn,Subgroup.mem_bot] at h
  exact commutatorElement_eq_one_iff_mul_comm.mp h

theorem commutator_fst (a b c : G) : ⁅a*b,c⁆ = a * ⁅b,c⁆ * a⁻¹ * ⁅a,c⁆ := by
  simp only [commutatorElement_def,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem commutator_snd (a b c : G) : ⁅a,b*c⁆ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹) := by
  simp only [commutatorElement_def,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

def brackets (s : List ι) (a u : ι → G) : G :=
  (s.map (fun i => ⁅a i,u i⁆)).prod

@[simp] theorem brackets_nil (a u : ι → G) : brackets [] a u = 1 := rfl
@[simp] theorem brackets_cons (a u : ι → G) (s : List ι) (i : ι) :
    brackets (i::s) a u = ⁅a i,u i⁆ * brackets s a u := rfl

theorem brackets_ext {s : List ι} {u v : ι → G} (a : ι → G)
    (h : ∀ i ∈ s, u i = v i) : brackets s a u = brackets s a v := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [brackets_cons,brackets_cons,h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

@[simp] theorem brackets_one (s : List ι) (a : ι → G) :
    brackets s a (fun _ => 1) = 1 := by
  induction s <;> simp_all [commutatorElement_def]

theorem brackets_map (q : G →* Q) (s : List ι) (a u : ι → G) :
    q (brackets s a u) = brackets s (q ∘ a) (q ∘ u) := by
  induction s <;> simp_all [map_commutatorElement]

theorem brackets_layer (s : List ι) (a u : ι → G)
    (hu : ∀ i, u i ∈ lowerCentral G n) : brackets s a u ∈ lowerCentral G (n+1) := by
  induction s with
  | nil => exact Subgroup.one_mem _
  | cons i s ih =>
    refine Subgroup.mul_mem _ ?_ ih
    change ⁅a i,u i⁆ ∈ ⁅lowerCentral G n, ⊤⁆
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (hu i)

theorem bracket_last (hn : lowerCentral G (n+2) = ⊥)
    {x : G} (hx : x ∈ lowerCentral G n) (a b : G) : Commute ⁅a,x⁆ b := by
  apply central_last hn
  change ⁅a,x⁆ ∈ ⁅lowerCentral G n, ⊤⁆
  rw [Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hx

theorem brackets_update (hn : lowerCentral G (n+2) = ⊥) (s : List ι) (a u v : ι → G)
    (hv : ∀ i, v i ∈ lowerCentral G n) :
    brackets s a (fun i => u i * v i) = brackets s a u * brackets s a v := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h := bracket_last hn (hv i) (a i)
    rw [brackets_cons,brackets_cons,brackets_cons,commutator_snd,
      (h (u i)).symm.eq,mul_inv_cancel_right,ih,mul_assoc,
      (h (brackets s a u)).left_comm,← mul_assoc]

theorem brackets_single [DecidableEq ι] {s : List ι} (hs : s.Nodup)
    {i : ι} (hi : i ∈ s) (a : ι → G) (x : G) :
    brackets s a (fun j => if j = i then x else 1) = ⁅a i,x⁆ := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hs
    by_cases h : j = i
    · subst j
      rw [brackets_cons,if_pos rfl,brackets_ext (v := fun _ => 1) a
        (fun j h => if_neg (by rintro rfl; contradiction)),brackets_one,mul_one]
    rw [brackets_cons,if_neg h,ih hs ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]
    simp [commutatorElement_def]

end Parafree.Pro
