module

public import Parafree.HmlLinkImage
public import Parafree.MagnusExact
public import Mathlib.Tactic.Group
public import Parafree.HmlContractible
public import Parafree.HmlRelativePerfect
public import Parafree.HmlTheoremE
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Based Wirtinger presentations and conjugating words
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

/-- Arcs split at the chosen base point. The word at an arc is the
partial longitude leading from the outgoing arc to that arc. -/
structure Wirtinger (α β : Type) where
  comp : β → α
  first : α → β
  last : α → β
  first_comp (i : α) : comp (first i) = i
  last_comp (i : α) : comp (last i) = i
  word : β → FreeGroup β
  start (i : α) : word (first i) = 1
  writhe : α → ℤ

namespace Wirtinger

variable {α β : Type} (D : Wirtinger α β)

abbrev letters : FreeGroup α →* FreeGroup β := FreeGroup.lift (FreeGroup.of ∘ D.first)

theorem letters_of (i : α) : D.letters (FreeGroup.of i) = FreeGroup.of (D.first i) :=
  FreeGroup.lift_apply_of

def longitudeWord (i : α) :=
  (FreeGroup.of (D.first i)) ^ (-D.writhe i) * D.word (D.last i)

def conjugate (a : β) :=
  (D.word a)⁻¹ * FreeGroup.of (D.first (D.comp a)) * D.word a

def rels : Set (FreeGroup β) :=
  Set.range (fun a => (FreeGroup.of a)⁻¹ * D.conjugate a) ∪
  Set.range (fun i => (FreeGroup.of (D.last i))⁻¹ * FreeGroup.of (D.first i))

abbrev GroupOf := FreeGroup β ⧸ Subgroup.normalClosure D.rels
abbrev arc : FreeGroup β →* D.GroupOf := QuotientGroup.mk' _
abbrev m : FreeGroup α →* D.GroupOf := D.arc.comp D.letters
abbrev longitude (i : α) := D.arc (D.longitudeWord i)

theorem m_of (i : α) : D.m (FreeGroup.of i) = D.arc (FreeGroup.of (D.first i)) := by
  rw [m,MonoidHom.comp_apply,D.letters_of]

theorem relation {x y : FreeGroup β} (h : x⁻¹*y ∈ D.rels) : D.arc x = D.arc y := by
  have he : D.arc (x⁻¹*y) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h)
  rwa [map_mul,map_inv,inv_mul_eq_one] at he

theorem arc_rule (a : β) :
    D.arc (FreeGroup.of a) =
      (D.arc (D.word a))⁻¹ * D.m (FreeGroup.of (D.comp a)) * D.arc (D.word a) := by
  have h : D.arc (FreeGroup.of a) = D.arc (D.conjugate a) :=
    D.relation (Or.inl ⟨a,rfl⟩)
  rw [h,conjugate,map_mul,map_mul,map_inv,D.m_of]

theorem join (i : α) :
    D.arc (FreeGroup.of (D.last i)) = D.arc (FreeGroup.of (D.first i)) :=
  D.relation (Or.inr ⟨i,rfl⟩)

theorem peripheral (i : α) : Commute (D.m (FreeGroup.of i)) (D.longitude i) := by
  have he := D.arc_rule (D.last i)
  rw [D.last_comp,D.join,← D.m_of,eq_comm,mul_assoc,inv_mul_eq_iff_eq_mul] at he
  have ht : Commute (D.m (FreeGroup.of i)) (D.arc (D.word (D.last i))) := he
  rw [longitude,longitudeWord,map_mul,map_zpow,← D.m_of]
  exact ((Commute.refl _).zpow_right _).mul_right ht

theorem normally : Subgroup.normalClosure (Set.range D.m) = ⊤ := by
  let H := Subgroup.normalClosure (Set.range D.m)
  have he (a : β) : D.arc (FreeGroup.of a) ∈ H := by
    rw [D.arc_rule]
    have hm : D.m (FreeGroup.of (D.comp a)) ∈ H := Subgroup.subset_normalClosure ⟨_,rfl⟩
    simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem _ hm (D.arc (D.word a))⁻¹
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure D.rels) x
  change D.arc y ∈ H
  induction y using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact H.one_mem
  | of a => exact he a
  | inv_of a ih => rw [map_inv]; exact H.inv_mem ih
  | mul _ _ ih ih' => rw [map_mul]; exact H.mul_mem ih ih'

/-- Index n stands for η_{n+1}. Quotient n kills γ_{n+1}. -/
def eta : ℕ → FreeGroup β →* FreeGroup α
  | 0 => FreeGroup.lift (FreeGroup.of ∘ D.comp)
  | n+1 => FreeGroup.lift fun a =>
      (eta n (D.word a))⁻¹ * FreeGroup.of (D.comp a) * eta n (D.word a)

theorem eta_succ (n : ℕ) (a : β) :
    D.eta (n+1) (FreeGroup.of a) =
      (D.eta n (D.word a))⁻¹ * FreeGroup.of (D.comp a) * D.eta n (D.word a) := by
  rw [eta,FreeGroup.lift_apply_of]

theorem eta_first (n : ℕ) (i : α) :
    D.eta n (FreeGroup.of (D.first i)) = FreeGroup.of i := by
  cases n with
  | zero => rw [eta,FreeGroup.lift_apply_of,Function.comp_apply,D.first_comp]
  | succ n => rw [D.eta_succ,D.start,map_one,inv_one,one_mul,mul_one,D.first_comp]

theorem eta_letters (n : ℕ) (x : FreeGroup α) : D.eta n (D.letters x) = x := by
  have he : (D.eta n).comp D.letters = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by rw [MonoidHom.comp_apply,D.letters_of,D.eta_first]; rfl
  exact DFunLike.congr_fun he x

end Wirtinger

end Parafree.Pro.Homology.Orr

end

/-!
## Successive approximations of Wirtinger generators in nilpotent quotients
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

namespace Wirtinger

variable {α β : Type} (D : Wirtinger α β)
variable {G : Type} [Group G] {n : ℕ}

theorem quot_zero (x : G) : quot G 0 x = 1 := quot_eq_one.mpr (Subgroup.mem_top x)

theorem improve {x y : G} (h : quot G n x = quot G n y) (a : G) :
    quot G (n+1) (x⁻¹*a*x) = quot G (n+1) (y⁻¹*a*y) := by
  let f := quot G (n+1)
  have he : x*y⁻¹ ∈ lowerCentral G n :=
    quot_eq_one.mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
  have hc := (central_last (nil_stage G (n+1)) (lower_map f n he) (f a)).eq
  rw [map_mul,map_inv] at hc
  change f (x⁻¹*a*x) = f (y⁻¹*a*y)
  simp only [map_mul,map_inv]
  calc
    _ = (f x)⁻¹ * (f a * (f x * (f y)⁻¹)) * f y := by group
    _ = (f y)⁻¹ * f a * f y := by rw [← hc]; group

theorem stable (n : ℕ) (u : FreeGroup β) :
    quot (FreeGroup α) n (D.eta n u) = quot (FreeGroup α) n (D.eta (n+1) u) := by
  induction n generalizing u with
  | zero => rw [quot_zero,quot_zero]
  | succ n ih =>
    suffices he : (quot (FreeGroup α) (n+1)).comp (D.eta (n+1)) =
        (quot (FreeGroup α) (n+1)).comp (D.eta (n+2)) from DFunLike.congr_fun he u
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,D.eta_succ n,D.eta_succ (n+1)]
    exact improve (ih _) _

theorem stable_le {i : ℕ} (hi : i ≤ n) (u : FreeGroup β) :
    quot (FreeGroup α) i (D.eta i u) = quot (FreeGroup α) i (D.eta n u) := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have he := congrArg (down (FreeGroup α) hn) (D.stable n u)
    rw [down_quot,down_quot] at he
    exact ih.trans he

theorem represent (n : ℕ) (u : FreeGroup β) :
    quot D.GroupOf n (D.m (D.eta n u)) = quot D.GroupOf n (D.arc u) := by
  induction n generalizing u with
  | zero => rw [quot_zero,quot_zero]
  | succ n ih =>
    suffices he : (quot D.GroupOf (n+1)).comp (D.m.comp (D.eta (n+1))) =
        (quot D.GroupOf (n+1)).comp D.arc from DFunLike.congr_fun he u
    apply FreeGroup.ext_hom
    intro a
    change quot D.GroupOf (n+1) (D.m (D.eta (n+1) (FreeGroup.of a))) =
      quot D.GroupOf (n+1) (D.arc (FreeGroup.of a))
    rw [D.eta_succ,map_mul D.m,map_mul D.m,map_inv,D.arc_rule]
    exact improve (ih _) _

theorem stage_surjective (n : ℕ) : Function.Surjective (onStage D.m n) := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral D.GroupOf n) y
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure D.rels) z
  exact ⟨quot (FreeGroup α) n (D.eta n w),(onStage_quot _ _ _).trans (D.represent n w)⟩

/-- Triviality of every longitude in each sufficiently long approximation. -/
def DeepLongitudes : Prop :=
  ∀ n i, quot (FreeGroup α) n (D.eta n (D.longitudeWord i)) = 1

variable {D} (h : D.DeepLongitudes)

include h in
theorem longitude_mem (i : α) (n : ℕ) : D.longitude i ∈ lowerCentral D.GroupOf n := by
  apply quot_eq_one.mp
  rw [longitude,← D.represent,← onStage_quot,h n i,map_one]

include h in
theorem last_value (i : α) (n : ℕ) :
    quot (FreeGroup α) n (D.eta n (D.word (D.last i))) =
      quot (FreeGroup α) n (FreeGroup.of i) ^ D.writhe i := by
  have he := h n i
  rwa [longitudeWord,map_mul,map_zpow,D.eta_first,map_mul,map_zpow,zpow_neg,
    inv_mul_eq_one,eq_comm] at he

include h in
theorem joined (i : α) (n : ℕ) :
    quot (FreeGroup α) n (D.eta n (FreeGroup.of (D.last i))) =
      quot (FreeGroup α) n (D.eta n (FreeGroup.of (D.first i))) := by
  rw [D.stable n,D.eta_succ,D.last_comp,D.eta_first,map_mul,map_mul,map_inv,last_value h]
  let x := quot (FreeGroup α) n (FreeGroup.of i)
  change (x ^ D.writhe i)⁻¹ * x * x ^ D.writhe i = x
  rw [mul_assoc,((Commute.refl x).zpow_right (D.writhe i)).eq,inv_mul_cancel_left]

theorem conjugate_value (a : β) (n : ℕ) :
    quot (FreeGroup α) n (D.eta n (FreeGroup.of a)) =
      quot (FreeGroup α) n (D.eta n (D.conjugate a)) := by
  rw [D.stable n,D.eta_succ,conjugate,map_mul (D.eta n),map_mul (D.eta n),
    map_inv (D.eta n),D.eta_first]

include h in
theorem stage_left (n : ℕ) : ∃ t : D.GroupOf →* Stage (FreeGroup α) n, ∀ x,
    t (D.m x) = quot (FreeGroup α) n x := by
  let f := (quot (FreeGroup α) n).comp (D.eta n)
  have he : Subgroup.normalClosure D.rels ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,inv_mul_eq_one]
      exact conjugate_value a n
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,inv_mul_eq_one]
      exact joined h i n
  exact ⟨QuotientGroup.lift _ f he,fun x => congrArg (quot _ n) (D.eta_letters n x)⟩

include h in
theorem stages : Stages D.m := by
  intro n
  obtain ⟨t,ht⟩ := stage_left h n
  refine ⟨?_,D.stage_surjective n⟩
  intro x y he
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) n) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) n) y
  have hs : (quot D.GroupOf n).ker ≤ t.ker := by
    rw [quot,QuotientGroup.ker_mk']
    exact lowerCentral_le_ker _ (nil_stage _ _)
  have hu := eq_on_fibers hs (show quot D.GroupOf n (D.m a) = quot D.GroupOf n (D.m b) from he)
  rw [ht,ht] at hu
  exact hu

end Wirtinger

end Parafree.Pro.Homology.Orr

end

/-!
## Lower central quotients, preferred longitudes and the reduced Milnor numbers
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

namespace Wirtinger

variable {α β : Type} (D : Wirtinger α β) [LinearOrder α]

/-- Milnor number indexed by the noncommutative monomial w and the
last component i. The empty monomial has its constant term removed. -/
def mu (w : List α) (i : α) : ℤ :=
  Magnus.coeff (D.eta w.length (D.longitudeWord i)) w

theorem mu_at {w : List α} {n : ℕ} (h : w.length ≤ n) (i : α) :
    D.mu w i = Magnus.coeff (D.eta n (D.longitudeWord i)) w := by
  apply Magnus.coeff_eq_of_rel (N := w.length) _ le_rfl
  rw [← quot_eq_one,map_mul,map_inv,D.stable_le h,inv_mul_cancel]

/-- Delete at least one entry of the complete index, then permute
the remaining entries cyclically. The span in ℤ is the gcd ideal. -/
def indeterminacy (w : List α) (i : α) : Submodule ℤ ℤ :=
  Submodule.span ℤ {z | ∃ (v : List α) (j : α), v.length < w.length ∧
    (∃ s t : List α, List.Sublist (s++t) (w++[i]) ∧ t++s = v++[j]) ∧ z = D.mu v j}

def Vanishing : Prop := ∀ w i, 0 < w.length → D.mu w i ∈ D.indeterminacy w i

theorem mu_nil (i : α) : D.mu [] i = 0 := Magnus.coeff_nil _

theorem all_mu (h : D.Vanishing) (w : List α) (i : α) : D.mu w i = 0 := by
  suffices he : ∀ n : ℕ, ∀ v : List α, v.length ≤ n → ∀ j, D.mu v j = 0 from
    he w.length w le_rfl i
  intro n
  induction n with
  | zero =>
    intro v hv j
    rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0),D.mu_nil]
  | succ n ih =>
    intro v hv j
    by_cases hz : 0 < v.length
    · have he : D.indeterminacy v j ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x,k,hx,_,rfl⟩
        exact (Submodule.mem_bot ℤ).mpr (ih x (by omega) k)
      exact (Submodule.mem_bot ℤ).mp (he (h v j hz))
    rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0),D.mu_nil]

variable [Finite α]

theorem deep_iff : D.Vanishing ↔ D.DeepLongitudes := by
  constructor
  · intro h n i
    rw [quot_eq_one,Magnus.mem_lower_iff]
    intro w hw
    rw [← D.mu_at (show w.length ≤ n by omega),D.all_mu h]
  · intro h w i _
    have he := Magnus.mem_lower_iff.mp (quot_eq_one.mp (h w.length i))
    have hz : D.mu w i = 0 := he w (by omega)
    rw [hz]
    exact Submodule.zero_mem _

theorem nilIso (h : D.Vanishing) : Stages D.m := stages (D.deep_iff.mp h)

theorem trivial_longitude (h : D.Vanishing) (i : α) (n : ℕ) :
    D.longitude i ∈ lowerCentral D.GroupOf n :=
  longitude_mem (D.deep_iff.mp h) i n

variable [Finite β]

theorem milnor_orr (h : D.Vanishing) :
    Stages D.m ∧ (∀ i n, D.longitude i ∈ lowerCentral D.GroupOf n) ∧
    (∀ i, onto (D.nilIso h) (D.longitude i) = 1) ∧
    Nonempty (Kan.Contraction.System (Kan.smaller (D.nilIso h))) ∧
    ∀ n : ℕ, Subsingleton (Kan.Pi (Kan.smaller (D.nilIso h)) n) :=
  ⟨D.nilIso h,D.trivial_longitude h,fun i => Orr.longitude _ (D.trivial_longitude h i),
    Kan.smaller_contraction _ D.normally,Kan.smaller_trivial _ D.normally⟩

end Wirtinger

end Parafree.Pro.Homology.Orr

end

/-!
## Reading a based diagram from its ordered signed undercrossings
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

/-- Arcs start at a base point or an undercrossing. The two arcs at
the base point are identified only by the closing relation. -/
abbrev Arc {α : Type} (count : α → ℕ) := (i : α) × Fin (count i + 1)

/-- The data used from a planar based diagram. We impose no planarity
restriction, so the results also hold for abstract crossing lists. -/
structure Diagram (α : Type) where
  count : α → ℕ
  over (i : α) : Fin (count i) → Arc count
  positive (i : α) : Fin (count i) → Bool

namespace Diagram

variable {α : Type} [DecidableEq α] (D : Diagram α)

def sign (i : α) (j : Fin (D.count i)) : ℤ := if D.positive i j then 1 else -1

def factor (i : α) (j : Fin (D.count i)) : FreeGroup (Arc D.count) :=
  FreeGroup.of (D.over i j) ^ D.sign i j

def successive (i : α) : ℕ → FreeGroup (Arc D.count)
  | 0 => 1
  | k+1 => successive i k * (if h : k < D.count i then D.factor i ⟨k,h⟩ else 1)

def self (i : α) : ℤ := ∑ j : Fin (D.count i),
  if (D.over i j).1 = i then D.sign i j else 0

def presentation : Wirtinger α (Arc D.count) where
  comp := Sigma.fst
  first i := ⟨i,0⟩
  last i := ⟨i,Fin.last (D.count i)⟩
  first_comp _ := rfl
  last_comp _ := rfl
  word a := D.successive a.1 a.2.val
  start _ := rfl
  writhe := D.self

abbrev startArc (i : α) (j : Fin (D.count i)) : Arc D.count := ⟨i,j.castSucc⟩
abbrev endArc (i : α) (j : Fin (D.count i)) : Arc D.count := ⟨i,j.succ⟩

theorem next_word (i : α) (j : Fin (D.count i)) :
    D.presentation.word (D.endArc i j) = D.presentation.word (D.startArc i j) * D.factor i j := by
  change D.successive i (j.val+1) = D.successive i j.val * _
  rw [successive,dif_pos j.isLt]

variable {G : Type} [Group G]

def Relations (t : FreeGroup (Arc D.count) →* G) : Prop :=
  (∀ i (j : Fin (D.count i)), t (FreeGroup.of (D.endArc i j)) =
    (t (D.factor i j))⁻¹ * t (FreeGroup.of (D.startArc i j)) * t (D.factor i j)) ∧
  ∀ i, t (FreeGroup.of (D.presentation.last i)) = t (FreeGroup.of (D.presentation.first i))

theorem crossings : D.Relations D.presentation.arc := by
  refine ⟨fun i j => ?_,D.presentation.join⟩
  rw [D.presentation.arc_rule,D.presentation.arc_rule,D.next_word,map_mul,mul_inv_rev]
  simp only [mul_assoc]
  rfl

theorem partial_relation {t : FreeGroup (Arc D.count) →* G} (h : D.Relations t)
    (a : Arc D.count) : t (FreeGroup.of a) = t (D.presentation.conjugate a) := by
  obtain ⟨i,j⟩ := a
  induction j using Fin.induction with
  | zero =>
    change t (FreeGroup.of (D.presentation.first i)) =
      t ((1 : FreeGroup (Arc D.count))⁻¹ * FreeGroup.of (D.presentation.first i) * 1)
    rw [inv_one,one_mul,mul_one]
  | succ j ih =>
    change t (FreeGroup.of (D.startArc i j)) = _ at ih
    change t (FreeGroup.of (D.endArc i j)) = t (D.presentation.conjugate (D.endArc i j))
    rw [h.1,ih,Wirtinger.conjugate,Wirtinger.conjugate,D.next_word,mul_inv_rev]
    simp only [map_mul,map_inv,mul_assoc]
    rfl

/-- This is the ordinary Wirtinger presentation with one conjugation
relation per crossing and one closing relation per component. -/
theorem universal (t : FreeGroup (Arc D.count) →* G) (h : D.Relations t) :
    ∃! f : D.presentation.GroupOf →* G, f.comp D.presentation.arc = t := by
  have he : Subgroup.normalClosure D.presentation.rels ≤ t.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,inv_mul_eq_one,D.partial_relation h]
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,inv_mul_eq_one,h.2]
  refine ⟨QuotientGroup.lift _ t he,rfl,fun f hf => ?_⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure D.presentation.rels) x
  exact DFunLike.congr_fun hf z

end Diagram

end Parafree.Pro.Homology.Orr

end

/-!
## Vanishing in terms of the longitudes in the actual group
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Revised

namespace Wirtinger

variable {α β : Type} (D : Wirtinger α β)

/-- Triviality of the longitudes in the group quotients also suffices.
The crucial induction does not assume injectivity of the meridian map. -/
theorem deep_of_longitudes (h : ∀ i, D.longitude i ∈ Revised.residual D.GroupOf) : D.DeepLongitudes := by
  intro n
  induction n with
  | zero => intro i; exact quot_zero _
  | succ n ih =>
    let F := FreeGroup α
    let f := (quot F (n+1)).comp (D.eta (n+1))
    have hj (i : α) : f (FreeGroup.of (D.last i)) = f (FreeGroup.of (D.first i)) := by
      have hl := ih i
      rw [longitudeWord,map_mul,map_zpow,D.eta_first,map_mul,map_zpow,zpow_neg,
        inv_mul_eq_one,eq_comm] at hl
      change quot F (n+1) (D.eta (n+1) (FreeGroup.of (D.last i))) =
        quot F (n+1) (D.eta (n+1) (FreeGroup.of (D.first i)))
      rw [D.eta_succ,D.last_comp,D.eta_first]
      have he := improve (x := D.eta n (D.word (D.last i)))
        (y := FreeGroup.of i ^ D.writhe i) (n := n) (by rwa [map_zpow]) (FreeGroup.of i)
      rw [he,mul_assoc,((Commute.refl (FreeGroup.of i)).zpow_right (D.writhe i)).eq,
        inv_mul_cancel_left]
    have he : Subgroup.normalClosure D.rels ≤ f.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
      · apply MonoidHom.mem_ker.mpr
        rw [map_mul,map_inv,inv_mul_eq_one]
        exact D.conjugate_value a (n+1)
      · apply MonoidHom.mem_ker.mpr
        rw [map_mul,map_inv,inv_mul_eq_one]
        exact hj i
    let t := QuotientGroup.lift _ f he
    intro i
    exact lowerCentral_le_ker t (nil_stage _ _) (Subgroup.mem_iInf.mp (h i) (n+1))

theorem vanishing_iff [LinearOrder α] [Finite α] :
    D.Vanishing ↔ ∀ i, D.longitude i ∈ Revised.residual D.GroupOf :=
  ⟨fun h i => Subgroup.mem_iInf.mpr (D.trivial_longitude h i),
    fun h => D.deep_iff.mpr (D.deep_of_longitudes h)⟩

end Wirtinger

end Parafree.Pro.Homology.Orr

end

/-!
## Finite central relations as positive certificates for Milnor vanishing
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Revised Subgroup
open scoped commutatorElement

namespace Wirtinger

variable {α β : Type} (D : Wirtinger α β)

/-- Use the presentation and impose that every word of S becomes central. -/
def centralRels (S : Set (FreeGroup β)) : Set (FreeGroup β) :=
  D.rels ∪ {z | ∃ u v : FreeGroup β, v ∈ S ∧ z = ⁅u,v⁆}

def Certificate (S : Set (FreeGroup β)) : Prop :=
  (∀ i, D.longitudeWord i ∈ S) ∧ S ⊆ normalClosure (D.centralRels S)

theorem cert_sound {S : Set (FreeGroup β)} (h : D.Certificate S) [LinearOrder α] [Finite α] :
    D.Vanishing := by
  have hs (n : ℕ) : ∀ x ∈ S, D.arc x ∈ lowerCentral D.GroupOf n := by
    induction n with
    | zero => exact fun _ _ => mem_top _
    | succ n ih =>
      have he : normalClosure (D.centralRels S) ≤ (lowerCentral D.GroupOf (n+1)).comap D.arc := by
        apply normalClosure_le_normal
        rintro x (hx | ⟨u,v,hv,rfl⟩)
        · apply mem_comap.mpr
          rw [show D.arc x = 1 from (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure hx)]
          exact one_mem _
        apply mem_comap.mpr
        rw [map_commutatorElement,lowerCentral,Subgroup.lowerCentralSeries_succ,commutator_comm]
        exact commutator_mem_commutator (mem_top _) (ih v hv)
      exact fun _ hx => he (h.2 hx)
  exact D.vanishing_iff.mpr fun i => mem_iInf.mpr fun n => hs n _ (h.1 i)

variable [LinearOrder α] [Finite α]

theorem genus_of_vanishing (h : D.Vanishing) (m : ℕ) (e : α ≃ Fin m) :
    Genus D.GroupOf m := by
  intro n
  obtain ⟨t⟩ := Acyclic.stage_equiv (FreeGroup.freeGroupCongr e) n
  exact ⟨(MulEquiv.ofBijective (onStage D.m n) (D.nilIso h n)).symm.trans t⟩

theorem words_for_kernel [Finite β] (h : D.Vanishing) :
    ∃ S : Set (FreeGroup β), S.Finite ∧ (∀ i, D.longitudeWord i ∈ S) ∧
      normalClosure (D.arc '' S) = Revised.residual D.GroupOf := by
  classical
  let _ := Fintype.ofFinite α
  have ht := D.genus_of_vanishing h _ (Fintype.equivFin α)
  obtain ⟨T,hT,e⟩ := ht.finite_normal
  choose v hv using (show Function.Surjective D.arc from QuotientGroup.mk'_surjective _)
  let S := (Set.range D.longitudeWord) ∪ v '' T
  refine ⟨S,(Set.finite_range _).union (hT.image _),fun i => Or.inl ⟨i,rfl⟩,le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ ⟨x,⟨i,rfl⟩|⟨t,ht',rfl⟩,rfl⟩
    · exact D.vanishing_iff.mp h i
    rw [hv,← e]
    exact subset_normalClosure ht'
  · rw [← e]
    apply normalClosure_le_normal
    intro x hx
    exact subset_normalClosure ⟨v x,Or.inr ⟨x,hx,rfl⟩,hv x⟩

theorem cert_complete [Finite β] (h : D.Vanishing) :
    ∃ S : Set (FreeGroup β), S.Finite ∧ D.Certificate S := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨S,hS,hl,hk⟩ := D.words_for_kernel h
  refine ⟨S,hS,hl,?_⟩
  let J := normalClosure (D.centralRels S)
  let q := QuotientGroup.mk' J
  have hr : normalClosure D.rels ≤ q.ker := by
    rw [QuotientGroup.ker_mk']
    exact normalClosure_mono Set.subset_union_left
  let f := QuotientGroup.lift _ q hr
  have he : Revised.residual D.GroupOf ≤ (center _).comap f := by
    rw [← hk]
    apply normalClosure_le_normal
    rintro _ ⟨x,hx,rfl⟩
    apply mem_comap.mpr
    apply mem_center_iff.mpr
    intro u
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective J u
    change q w * q x = q x * q w
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Or.inr ⟨w,x,hx,rfl⟩))
  have hz : Revised.residual D.GroupOf ≤ f.ker := by
    rw [← (D.genus_of_vanishing h _ (Fintype.equivFin α)).perfect]
    apply commutator_le.mpr
    intro u _ v hv
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (he hv) _
  intro x hx
  have hx' : D.arc x ∈ Revised.residual D.GroupOf := hk ▸
    (show D.arc x ∈ normalClosure (D.arc '' S) from subset_normalClosure ⟨x,hx,rfl⟩)
  exact (QuotientGroup.eq_one_iff (N := J) x).mp (hz hx')

end Wirtinger

end Parafree.Pro.Homology.Orr

end

/-!
## Finite word witnesses for membership in a normal closure
-/

namespace Parafree.Pro.Homology.Orr

open Subgroup
open scoped commutatorElement

namespace Wirtinger

abbrev Reason (α β : Type) := (α ⊕ β) ⊕ (FreeGroup β × FreeGroup β)
abbrev Factor (α β : Type) := FreeGroup β × Reason α β × Bool
abbrev Rows (α β : Type) := List (FreeGroup β × List (Factor α β))

variable {α β : Type} [DecidableEq β] (D : Wirtinger α β)
variable (S : List (FreeGroup β))

/-- The extra word v is accepted only when it is on the proposed finite list. -/
def rule : Reason α β → FreeGroup β
  | .inl (.inl i) => (FreeGroup.of (D.last i))⁻¹ * FreeGroup.of (D.first i)
  | .inl (.inr a) => (FreeGroup.of a)⁻¹ * D.conjugate a
  | .inr (u,v) => if v ∈ S then ⁅u,v⁆ else 1

def factor (t : Factor α β) : FreeGroup β :=
  let v := t.1 * D.rule S t.2.1 * t.1⁻¹
  if t.2.2 then v else v⁻¹

def derive (s : List (Factor α β)) := (s.map (D.factor S)).prod

theorem rule_legal (a : Reason α β) :
    D.rule S a ∈ normalClosure (D.centralRels {x | x ∈ S}) := by
  rcases a with (i|b)|⟨u,v⟩
  · exact subset_normalClosure (.inl (.inr ⟨i,rfl⟩))
  · exact subset_normalClosure (.inl (.inl ⟨b,rfl⟩))
  by_cases hv : v ∈ S
  · rw [rule,if_pos hv]
    exact subset_normalClosure (.inr ⟨u,v,hv,rfl⟩)
  rw [rule,if_neg hv]
  exact one_mem _

theorem derive_legal (s : List (Factor α β)) :
    D.derive S s ∈ normalClosure (D.centralRels {x | x ∈ S}) := by
  let J := normalClosure (D.centralRels {x | x ∈ S})
  apply J.list_prod_mem
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  have hh := (inferInstance : J.Normal).conj_mem _ (D.rule_legal S t.2.1) t.1
  unfold factor
  split
  · exact hh
  exact J.inv_mem hh

theorem derive_inv (s : List (Factor α β)) :
    ∃ t, D.derive S t = (D.derive S s)⁻¹ := by
  induction s with
  | nil => exact ⟨[],by simp [derive]⟩
  | cons a s ih =>
    obtain ⟨t,ht⟩ := ih
    let b : Factor α β := (a.1,a.2.1,!a.2.2)
    have he : D.factor S b = (D.factor S a)⁻¹ := by
      simp only [factor,b]
      cases a.2.2 <;> simp
    refine ⟨t ++ [b],?_⟩
    unfold derive at *
    rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,List.map_nil,
      List.prod_nil,mul_one,he,ht,List.map_cons,List.prod_cons,mul_inv_rev]

theorem derive_exists {x : FreeGroup β}
    (hx : x ∈ normalClosure (D.centralRels {x | x ∈ S})) :
    ∃ s, D.derive S s = x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hy,hc⟩ := Set.mem_iUnion.mp hy
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    have hr : ∃ a : Reason α β, D.rule S a = y := by
      rcases hy with (⟨b,rfl⟩|⟨i,rfl⟩)|⟨u,v,hv,rfl⟩
      · exact ⟨.inl (.inr b),rfl⟩
      · exact ⟨.inl (.inl i),rfl⟩
      exact ⟨.inr (u,v),by rw [rule,if_pos (show v ∈ S from hv)]⟩
    obtain ⟨a,rfl⟩ := hr
    exact ⟨[(g,a,true)],by simpa only [derive,List.map_singleton,List.prod_singleton,
      factor,if_true] using hg⟩
  | one => exact ⟨[],by simp [derive]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨s++t,by rw [derive,List.map_append,List.prod_append]; rfl⟩
  | inv x _ hx =>
    obtain ⟨s,rfl⟩ := hx
    exact D.derive_inv S s

end Wirtinger

end Parafree.Pro.Homology.Orr

/-!
## Verification and completeness of the two finite tests for link diagrams
-/

namespace Parafree.Pro.Homology.Orr

namespace Wirtinger

variable {α β : Type} [LinearOrder α] [DecidableEq β] [Fintype α]
variable (D : Wirtinger α β)

def words (r : Rows α β) := r.map Prod.fst

def Valid (r : Rows α β) : Prop :=
  (∀ i, D.longitudeWord i ∈ words r) ∧
  ∀ c ∈ r, D.derive (words r) c.2 = c.1

instance (r : Rows α β) : Decidable (D.Valid r) := by
  unfold Valid
  infer_instance

theorem valid_vanishing (r : Rows α β) (h : D.Valid r) : D.Vanishing := by
  apply D.cert_sound (S := {x | x ∈ words r})
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show x ∈ words r from hx)
  rw [← h.2 c hc]
  exact D.derive_legal _ _

theorem valid_exists [Finite β] (h : D.Vanishing) : ∃ r, D.Valid r := by
  classical
  obtain ⟨S,hS,hs⟩ := D.cert_complete h
  let L := hS.toFinset.toList
  have he : {x | x ∈ L} = S := by ext; simp [L]
  have hw (x : FreeGroup β) (hx : x ∈ L) : ∃ t, D.derive L t = x := by
    apply D.derive_exists
    rw [he]
    exact hs.2 (he ▸ (show x ∈ {x | x ∈ L} from hx))
  let f (x : FreeGroup β) := if hx : x ∈ L then (hw x hx).choose else []
  let r : Rows α β := L.map fun x => (x,f x)
  have he' : words r = L := by simp [words,r,Function.comp_def]
  refine ⟨r,?_,?_⟩
  · intro i
    rw [he']
    simpa [L] using hs.1 i
  · intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    rw [he']
    change D.derive L (f x) = x
    rw [show f x = (hw x hx).choose by unfold f; rw [dif_pos hx]]
    exact (hw x hx).choose_spec

omit [DecidableEq β] [Fintype α] in
theorem fail_iff : ¬ D.Vanishing ↔ ∃ z : List α × α, D.mu z.1 z.2 ≠ 0 := by
  constructor
  · intro h
    by_contra! hh
    exact h fun w i _ => by rw [show D.mu w i = 0 from hh (w,i)];exact Submodule.zero_mem _
  rintro ⟨⟨w,i⟩,hne⟩ hv
  exact hne (D.all_mu hv w i)

end Wirtinger

end Parafree.Pro.Homology.Orr

/-!
## An executable decision procedure for the simultaneous vanishing of the Milnor invariants
-/

namespace Parafree.Pro.Homology.Orr

open Encodable

section Tests

variable {A : Type} [Encodable A] (T : A → Prop) [DecidablePred T]

def test (n : ℕ) : Bool :=
  match decode (α := A) n with
  | none => false
  | some a => decide (T a)

theorem found (n : ℕ) (h : test T n = true) : ∃ a, T a := by
  unfold test at h
  split at h
  · contradiction
  exact ⟨_,of_decide_eq_true h⟩

theorem encoded {a : A} (h : T a) : test T (encode a) = true := by
  unfold test
  rw [encodek]
  exact decide_eq_true h

variable {B : Type} [Encodable B] (U : B → Prop) [DecidablePred U] {P : Prop}

theorem halts (h : P ↔ ∃ a, T a) (k : ¬P ↔ ∃ b, U b) :
    ∃ n, (test T n || test U n) = true := by
  by_cases hp : P
  · obtain ⟨a,ha⟩ := h.mp hp
    exact ⟨encode a,by rw [encoded T ha]; rfl⟩
  obtain ⟨b,hb⟩ := k.mp hp
  exact ⟨encode b,by rw [encoded U hb,Bool.or_true]⟩

/-- Dovetail two searches. The existence proof is used only for termination. -/
def both (h : P ↔ ∃ a, T a) (k : ¬P ↔ ∃ b, U b) : Decidable P :=
  let n := Nat.find (halts T U h k)
  if ht : test T n = true then isTrue (h.mpr (found T n ht))
  else isFalse (k.mpr (found U n ((Bool.or_eq_true _ _).mp
    (Nat.find_spec (halts T U h k)) |>.resolve_left ht)))

end Tests

namespace Wirtinger

variable {α β : Type} [LinearOrder α] [DecidableEq β] [Fintype α] [Finite β]
    [Encodable α] [Encodable β] (D : Wirtinger α β)

local instance wordsEncodable : Encodable (FreeGroup β) :=
  Encodable.ofLeftInverse FreeGroup.toWord FreeGroup.mk (fun _ => FreeGroup.mk_toWord)

/-- No oracle for equality in the presented group and no nilpotency cutoff. -/
def search : Decidable D.Vanishing :=
  both D.Valid (fun z : List α × α => D.mu z.1 z.2 ≠ 0)
    ⟨D.valid_exists,fun ⟨r,h⟩ => D.valid_vanishing r h⟩ D.fail_iff

/-- Handle literal triviality and nonzero linking numbers immediately. -/
def algorithm : Decidable D.Vanishing :=
  if h : ∀ i, D.longitudeWord i = 1 then
    isTrue (D.deep_iff.mpr fun n i => by rw [h,map_one,map_one])
  else if h : ∃ i j : α, D.mu [i] j ≠ 0 then
    isFalse (by obtain ⟨i,j,hij⟩ := h; exact D.fail_iff.mpr ⟨([i],j),hij⟩)
  else D.search

end Wirtinger

namespace Diagram

variable {m : ℕ} (D : Diagram (Fin m))

def decideMilnor : Bool := @decide D.presentation.Vanishing D.presentation.algorithm

theorem decideMilnor_spec : D.decideMilnor = true ↔ D.presentation.Vanishing := by
  let _ := D.presentation.algorithm
  exact decide_eq_true_iff

theorem decideMilnor_lower : D.decideMilnor = true ↔
    ∀ i n, D.presentation.longitude i ∈ lowerCentral D.presentation.GroupOf n := by
  rw [D.decideMilnor_spec,D.presentation.vanishing_iff]
  exact forall_congr' fun i => Subgroup.mem_iInf

end Diagram

end Parafree.Pro.Homology.Orr
