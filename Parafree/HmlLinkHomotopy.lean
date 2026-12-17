module

public import Parafree.HmlNaturalOrr
public import Parafree.HmlHigher
public import Parafree.HmlLinkClass
public import Parafree.HmlContractible
public import Parafree.HmlCofiber
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.Algebra.Category.Grp.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The reduced three-sphere as a simplex with its boundary collapsed
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Sphere

variable {m n : ℕ} {f g : ℕ → ℕ}

/-- Onto on the displayed interval. -/
def Covers (n k : ℕ) (f : ℕ → ℕ) : Prop := ∀ j, j ≤ k → ∃ i, i ≤ n ∧ f i = j

abbrev TopCell (n : ℕ) :=
  {u : ℕ → ℕ // Valid n 3 u ∧ Covers n 3 u ∧ clip n u = u}

theorem inherits (hg : Valid m n g) (ht : Covers m 3 (f ∘ g)) : Covers n 3 f := by
  intro j hj
  obtain ⟨i,hi,he⟩ := ht j hj
  exact ⟨g i,hg.le hi,he⟩

theorem clip_covers (h : Covers n 3 f) : Covers n 3 (clip n f) := by
  intro j hj
  obtain ⟨i,hi,he⟩ := h j hj
  exact ⟨i,hi,(clip_at f hi).trans he⟩

open scoped Classical in
def collapse (hf : Valid n 3 f) : Option (TopCell n) :=
  if h : Covers n 3 f then some ⟨clip n f,clip_valid hf,clip_covers h,clip_clip _ _⟩ else none

theorem boundary (hf : Valid n 3 f) (h : ¬ Covers n 3 f) :
    collapse hf = none := by rw [collapse,dif_neg h]

theorem full (a : TopCell n) : collapse a.property.1 = some a := by
  rw [collapse,dif_pos a.property.2.1]
  exact congrArg some (Subtype.ext a.property.2.2)

theorem collapse_eq (hf : Valid n 3 f) (hg : Valid n 3 g)
    (h : ∀ i, i ≤ n → f i = g i) : collapse hf = collapse hg := by
  have he : Covers n 3 f ↔ Covers n 3 g := by
    constructor
    · intro t j hj
      obtain ⟨i,hi,hu⟩ := t j hj
      exact ⟨i,hi,(h i hi).symm.trans hu⟩
    · intro t j hj
      obtain ⟨i,hi,hu⟩ := t j hj
      exact ⟨i,hi,(h i hi).trans hu⟩
  by_cases u : Covers n 3 f
  · rw [collapse,collapse,dif_pos u,dif_pos (he.mp u)]
    exact congrArg some (Subtype.ext (clip_eq h))
  rw [boundary hf u,boundary hg (mt he.mpr u)]

def restrict (hg : Valid m n g) : Option (TopCell n) → Option (TopCell m)
  | none => none
  | some a => collapse (a.property.1.comp hg)

theorem restrict_collapse (hf : Valid n 3 f) (hg : Valid m n g) :
    restrict hg (collapse hf) = collapse (hf.comp hg) := by
  by_cases h : Covers n 3 f
  · rw [collapse,dif_pos h,restrict]
    exact collapse_eq _ _ fun i hi => clip_at f (hg.le hi)
  rw [boundary hf h,boundary _ (mt (inherits hg) h)]
  rfl

/-- Δ[3] / ∂Δ[3]. The basepoint is none. -/
def S : Shape where
  obj n := Option (TopCell n)
  pull _ h := restrict h
  congr h x := by
    cases x with
    | none => rfl
    | some a =>
      simp only [restrict]
      apply collapse_eq
      exact fun i hi => congrArg a.val (h i hi)
  ident x := by
    cases x with
    | none => rfl
    | some a => exact full a
  trans hf hg x := by
    cases x with
    | none => rfl
    | some a => exact restrict_collapse (a.property.1.comp hf) hg

def base (n : ℕ) : S.obj n := none

theorem pull_base (hf : Valid m n f) : S.pull f hf (base n) = base m := rfl
theorem pull_collapse (hf : Valid n 3 f) (hg : Valid m n g) :
    S.pull g hg (collapse hf) = collapse (hf.comp hg) := restrict_collapse hf hg

def volume : TopCell 3 := ⟨clip 3 id,clip_valid ⟨monotone_id,le_rfl⟩,
  clip_covers (fun j hj => ⟨j,hj,rfl⟩),clip_clip _ _⟩

theorem at_zero (u : TopCell n) : u.val 0 = 0 := by
  obtain ⟨i,_,hi⟩ := u.property.2.1 0 (Nat.zero_le _)
  exact Nat.eq_zero_of_le_zero ((u.property.1.1 (Nat.zero_le i)).trans hi.le)

theorem at_top (u : TopCell n) : u.val n = 3 := by
  obtain ⟨i,hi,he⟩ := u.property.2.1 3 le_rfl
  exact le_antisymm u.property.1.2 (he.ge.trans (u.property.1.1 hi))

theorem dimension (u : TopCell n) :
    ∃ i j, 0 < i ∧ i < j ∧ j < n ∧ u.val i = 1 ∧ u.val j = 2 := by
  obtain ⟨i,hi,he⟩ := u.property.2.1 1 (by decide)
  obtain ⟨j,hj,hf⟩ := u.property.2.1 2 (by decide)
  refine ⟨i,j,?_,?_,?_,he,hf⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,at_zero] at he
    contradiction
  · by_contra! h
    have := u.property.1.1 h
    omega
  · by_contra! h
    rw [le_antisymm hj h,at_top] at hf
    contradiction

theorem small (hn : n ≤ 2) (x : S.obj n) : x = base n := by
  cases x with
  | none => rfl
  | some a =>
    obtain ⟨i,j,hi,hij,hj,_⟩ := dimension a
    omega

theorem unique (u : TopCell 3) : u = volume := by
  obtain ⟨i,j,hi,hij,hj,he,hf⟩ := dimension u
  rw [show i = 1 by omega] at he
  rw [show j = 2 by omega] at hf
  apply Subtype.ext
  exact u.property.2.2.symm.trans (clip_eq (v := u.val) (w := id) (n := 3) (by
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
    · exact at_zero _
    · exact he
    · exact hf
    · exact at_top _))

end Sphere

end Parafree.Pro.Homology.Kan

end

/-!
## Every Moore two-sphere gives a morphism out of the three-sphere loop group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Sphere

variable {m n : ℕ} {f g : ℕ → ℕ}

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]

def shift (u : ℕ → ℕ) (i : ℕ) := u (i+1) - 1

theorem shift_valid (hu : Valid (n+1) 3 f) : Valid n 2 (shift f) := by
  refine ⟨fun _ _ h => Nat.sub_le_sub_right (hu.1 (Nat.succ_le_succ h)) _,?_⟩
  have := hu.2
  unfold shift
  omega

theorem misses (x : Z X 2) (hf : Valid n 2 f) (h : ¬ Covers n 2 f) : res n f x.val = 1 := by
  unfold Covers at h
  push Not at h
  obtain ⟨i,hi,hu⟩ := h
  let g (j : ℕ) := if f j < i then f j else f j - 1
  have hg : Valid n 1 g := by
    constructor
    · intro a b hab
      have := hf.1 hab
      unfold g
      split_ifs <;> omega
    · have := hf.2
      unfold g
      split <;> omega
  have he : res n f x.val = res n g (d i x.val) := by
    rw [d,res_comp (skip_valid _ _) hg]
    apply res_eq
    intro k hk
    have := hu k hk
    simp only [Function.comp_apply,skip,g]
    split_ifs <;> omega
  rw [he,mem_Z.mp x.property i hi,map_one]

variable (x : Z X 2)

def value : S.obj (n+1) → X n
  | none => 1
  | some a => if a.val 1 = 0 then 1 else res n (shift a.val) x.val

theorem value_collapse (hf : Valid (n+1) 3 f) :
    value x (collapse hf) =
      if f 0 = 0 ∧ f 1 ≠ 0 then res n (shift f) x.val else 1 := by
  by_cases h : Covers (n+1) 3 f
  · have h₀ : f 0 = 0 := by
      obtain ⟨i,_,hi⟩ := h 0 (Nat.zero_le _)
      exact Nat.eq_zero_of_le_zero ((hf.1 (Nat.zero_le i)).trans hi.le)
    rw [collapse,dif_pos h,value]
    change (if clip (n+1) f 1 = 0 then 1 else res n (shift (clip (n+1) f)) x.val) = _
    simp only [clip_at f (by omega : 1 ≤ n+1)]
    by_cases h₁ : f 1 = 0
    · rw [if_pos h₁,if_neg (fun u => u.2 h₁)]
    rw [if_neg h₁,if_pos ⟨h₀,h₁⟩]
    apply res_eq
    intro i hi
    rw [shift,shift,clip_at f (by omega : i+1 ≤ n+1)]
  rw [boundary hf h,value]
  split
  · rename_i hu
    symm
    apply misses x (shift_valid hf)
    intro ht
    apply h
    intro i hi
    cases i with
    | zero => exact ⟨0,Nat.zero_le _,hu.1⟩
    | succ i =>
      obtain ⟨j,hj,he⟩ := ht i (by omega)
      have := hf.1 (show 1 ≤ j+1 by omega)
      unfold shift at he
      exact ⟨j+1,by omega,by omega⟩
  rfl

theorem value_natural {u : ℕ → ℕ} (hu : Valid (n+1) 3 u) (hf : Valid m n f) :
    res m f (value x (collapse hu)) =
      value x (collapse (hu.comp (Shape.lead₀ hf))) *
      (value x (collapse (hu.comp (Shape.lead₁ hf))))⁻¹ := by
  rw [value_collapse,value_collapse,value_collapse]
  change _ =
    (if u 0 = 0 ∧ u (f 0 + 1) ≠ 0 then res m (shift (u ∘ Shape.lead 0 f)) x.val else 1) *
    (if u 1 = 0 ∧ u (f 0 + 1) ≠ 0 then res m (shift (u ∘ Shape.lead 1 f)) x.val else 1)⁻¹
  by_cases h₀ : u 0 = 0
  · by_cases h₁ : u 1 = 0
    · have hs : shift (u ∘ Shape.lead 0 f) = shift (u ∘ Shape.lead 1 f) := rfl
      simp only [h₀,h₁,hs,ne_eq,not_true_eq_false,true_and,if_false,map_one,mul_inv_cancel]
    have hn : u (f 0 + 1) ≠ 0 := by
      have := hu.1 (show 1 ≤ f 0 + 1 by omega)
      omega
    simp only [h₀,h₁,hn,ne_eq,not_false_eq_true,and_self,if_true,false_and,if_false,inv_one,mul_one,
      res_comp (shift_valid hu) hf]
    rfl
  have h₁ : u 1 ≠ 0 := by
    have := hu.1 (show 0 ≤ 1 by decide)
    omega
  simp [h₀,h₁]

def twist : Shape.Twist S X where
  letter := value x
  erase {n} a := by
    cases a with
    | none => rfl
    | some a =>
      change value x (collapse (a.property.1.comp (dup_valid (Nat.zero_le n)))) = 1
      rw [value_collapse,if_neg (fun h => h.2 h.1)]
  natural {m n} {f} hf a := by
    cases a with
    | none => exact (map_one _).trans (mul_inv_cancel _).symm
    | some a =>
      rw [← full a,pull_collapse,pull_collapse]
      exact value_natural x a.property.1 hf

end Sphere

end Parafree.Pro.Homology.Kan

end

/-!
## The fundamental sphere and the universal property of its loop group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Sphere

variable {m n : ℕ} {f g : ℕ → ℕ}

theorem trivial_letter {i : ℕ} (hi : i ≤ 1) (a : S.obj (i+1)) : S.letter a = 1 := by
  rw [small (by omega) a]
  exact S.erase (base i)

theorem low {i : ℕ} (hi : i ≤ 1) (x : S.Loops i) : x = 1 := by
  have he : MonoidHom.id (S.Loops i) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.id_apply,← S.letter_of,trivial_letter hi]
    rfl
  exact DFunLike.congr_fun he x

def gen : Z S.Loops 2 := ⟨S.letter (some volume),mem_Z.mpr fun _ _ => low le_rfl _⟩

theorem based (v : TopCell (n+1)) (h : v.val 1 = 0) :
    some v ∈ Set.range (S.duplicate (n := n)) := by
  refine ⟨collapse (v.property.1.comp (skip_valid _ 0)),?_⟩
  refine (restrict_collapse (v.property.1.comp (skip_valid _ 0))
    (dup_valid (Nat.zero_le n))).trans (Eq.trans ?_ (full v))
  apply collapse_eq
  intro i hi
  cases i with
  | zero => exact h.trans (at_zero v).symm
  | succ i => simp [skip,dup]

theorem volume_pull (hf : Valid n 3 f) :
    S.pull f hf (some volume) = collapse hf := by
  change collapse (volume.property.1.comp hf) = _
  exact collapse_eq _ _ fun i hi => clip_at id (hf.le hi)

theorem res_gen (hf : Valid n 2 f) :
    res n f gen.val = S.letter (collapse (Shape.lead₀ hf)) := by
  refine (S.universal.natural hf (some volume)).trans ?_
  have h : ¬ Covers (n+1) 3 (Shape.lead 1 f) := by
    intro he
    obtain ⟨i,hi,hu⟩ := he 0 (Nat.zero_le _)
    cases i <;> simp [Shape.lead] at hu
  change S.letter _ * (S.letter _)⁻¹ = _
  rw [volume_pull,volume_pull,boundary _ h,
    show S.letter (n := n) none = 1 from S.erase (base n),inv_one,mul_one]

theorem generator (a : S.Letters n) :
    ∃ f, Valid n 2 f ∧ (FreeGroup.of a : S.Loops n) = res n f gen.val := by
  obtain ⟨(_|v),hv⟩ := a
  · exact False.elim (hv ⟨base n,rfl⟩)
  have he : v.val 1 ≠ 0 := fun h => hv (based v h)
  refine ⟨shift v.val,shift_valid v.property.1,?_⟩
  rw [res_gen (shift_valid v.property.1),← S.letter_of]
  apply congrArg S.letter
  change some v = _
  rw [← full v]
  apply collapse_eq
  intro i hi
  cases i with
  | zero => exact at_zero _
  | succ i =>
    have := v.property.1.1 (show 1 ≤ i+1 by omega)
    simp only [Shape.lead,shift]
    omega

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]

theorem value_gen (x : Z X 2) : (twist x).descend.map 2 gen.val = x.val := by
  refine ((twist x).descend_letter (n := 2) (some volume)).trans ?_
  change value x (some volume) = _
  rw [value,if_neg (by decide : volume.val 1 ≠ 0)]
  apply res_id
  intro i hi
  change min (i+1) 3 - 1 = i
  omega

/-- A based sphere map in the loop model is specified by a single Moore cycle. -/
def maps (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] :
    Morph S.Loops X ≃ Z X 2 where
  toFun t := t.sphere gen
  invFun x := (twist x).descend
  left_inv t := by
    apply Morph.ext
    intro i
    apply FreeGroup.ext_hom
    intro a
    obtain ⟨f,hf,he⟩ := generator a
    rw [he,Morph.natural _ hf,Morph.natural _ hf,value_gen]
    rfl
  right_inv x := Subtype.ext (value_gen x)

def fundamental : S.Positive 1 := Additive.ofMul (cls gen)

theorem representatives (z : GroupAt X 1) :
    ∃ t : Morph S.Loops X, t.atGroup 1 fundamental = z := by
  obtain ⟨x,hx⟩ := cls_surj z.toMul
  obtain ⟨t,ht⟩ := (maps X).surjective x
  exact ⟨t,congrArg Additive.ofMul ((congrArg cls ht).trans hx)⟩

end Sphere

end Parafree.Pro.Homology.Kan

end

/-!
## Infinite cyclicity and the degree of the fundamental three-sphere
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Sphere

variable {m n : ℕ} {f g : ℕ → ℕ}

theorem duplicate_index (hf : Valid 3 2 f) : ∃ i, i ≤ 2 ∧ f i = f (i+1) := by
  by_contra! h
  have := hf.2
  have := hf.1 (show 0 ≤ 1 by decide)
  have := hf.1 (show 1 ≤ 2 by decide)
  have := hf.1 (show 2 ≤ 3 by decide)
  have h0 : f 0 ≠ f 1 := h 0 (by decide)
  have h1 : f 1 ≠ f 2 := h 1 (by decide)
  have h2 : f 2 ≠ f 3 := h 2 le_rfl
  omega

theorem degenerate (a : S.Letters 3) :
    ∃ (i : ℕ) (x : S.Loops 2), i ≤ 2 ∧ FreeGroup.of a = s i x := by
  obtain ⟨f,hf,he⟩ := generator a
  obtain ⟨i,hi,h⟩ := duplicate_index hf
  refine ⟨i,d i (res 3 f gen.val),hi,?_⟩
  rw [he,s,d,res_comp hf (skip_valid _ _),res_comp (hf.comp (skip_valid _ _)) (dup_valid hi)]
  apply res_eq
  intro j hj
  simp only [Function.comp_apply,skip,dup]
  by_cases hh : j = i
  · subst j
    rw [if_pos le_rfl,if_neg (lt_irrefl _),h]
  split_ifs <;> congr 1 <;> omega

theorem bd_s (x : S.Loops 2) {i : ℕ} (hi : i ≤ 2) :
    bd S.Loops 2 (ab (s i x)) = 0 := by
  have hz : x ∈ Z S.Loops 2 := mem_Z.mpr fun _ _ => low le_rfl _
  have hf (k : ℕ) : face k (ab x) = 0 := by rw [face,abMap_apply,low le_rfl (d k x),ab_one]
  rw [← abMap_apply]
  change bd S.Loops 2 (degen i (ab x)) = 0
  by_cases h : i ≤ 1
  · rw [bd_degen h (bd_cycle hz) (fun j _ => hf j),hf,map_zero,smul_zero]
  rw [show i = 2 by omega,bd_apply,alt_tail 3,alt_tail 2,alt_tail 1,alt_tail 0,alt_zero]
  rw [face_degen_lt (show 0 ≤ 1 by decide) le_rfl,
    face_degen_lt (show 1 ≤ 1 by decide) le_rfl,face_degen le_rfl,face_degen' le_rfl,
    hf,hf,map_zero,sub_zero,sub_self,sub_zero,sub_zero]

theorem bd_zero (x : S.Loops 3) : bd S.Loops 2 (ab x) = 0 := by
  induction x using FreeGroup.induction_on with
  | C1 => rw [ab_one,map_zero]
  | of a =>
    obtain ⟨i,y,h,he⟩ := degenerate a
    rw [he,bd_s y h]
  | inv_of a h => rw [ab_inv,map_neg,h,neg_zero]
  | mul a b ha hb => rw [ab_mul,map_add,ha,hb,add_zero]

theorem ab_zero {x : S.Loops 2} (hx : x ∈ B S.Loops 2) : ab x = 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_B.mp hx
  rw [← bd_N (mem_N.mpr hy),bd_zero]

theorem letter_unique (a : S.Letters 2) : FreeGroup.of a = gen.val := by
  obtain ⟨(_|v),hv⟩ := a
  · exact False.elim (hv ⟨base 2,rfl⟩)
  rw [← S.letter_of]
  change S.letter (some v) = _
  rw [unique v]
  rfl

theorem generates (x : S.Loops 2) : ∃ i : ℤ, gen.val^i = x := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨0,zpow_zero _⟩
  | of a => exact ⟨1,(zpow_one _).trans (letter_unique a).symm⟩
  | inv_of a ha =>
    obtain ⟨i,hi⟩ := ha
    exact ⟨-i,by rw [zpow_neg,hi]⟩
  | mul a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j,by rw [zpow_add,hi,hj]⟩

def degree : Ab (S.Loops 2) →+ ℤ :=
  abHomEquiv _ _ (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ))

theorem degree_gen : degree (ab gen.val) = 1 := by
  have hv : some volume ∉ Set.range (S.duplicate (n := 2)) := by
    rintro ⟨y,hy⟩
    rw [small le_rfl y] at hy
    contradiction
  rw [← letter_unique ⟨some volume,hv⟩,degree,abHomEquiv_apply,FreeGroup.lift_apply_of]
  rfl

def countCycles : Additive (Z S.Loops 2) →+ ℤ :=
  AddMonoidHom.mk' (fun y => degree (ab y.toMul.val))
    (fun a b => show degree (ab (a.toMul.val * b.toMul.val)) = _ by
      rw [ab_mul,map_add])

theorem count_boundary (x : Additive (Z S.Loops 2)) (hx : projClass x = 0) :
    countCycles x = 0 := by
  have hb := (cls_one (x := x.toMul)).mp (congrArg Additive.toMul hx)
  change degree (ab x.toMul.val) = 0
  rw [ab_zero hb,map_zero]

def count : S.Positive 1 →+ ℤ := descendClass countCycles count_boundary

theorem count_gen : count fundamental = 1 :=
  (descendClass_val countCycles count_boundary gen).trans degree_gen

def degreeIso : ℤ ≃+ S.Positive 1 where
  toFun i := i • fundamental
  invFun := count
  map_add' i j := add_smul i j _
  left_inv i := by rw [map_zsmul,count_gen,zsmul_eq_mul,mul_one,Int.cast_id]
  right_inv z := by
    obtain ⟨a,ha⟩ := cls_surj z.toMul
    obtain ⟨i,hi⟩ := generates a.val
    have hu : i • fundamental = z :=
      Additive.toMul.injective ((map_zpow cls gen i).symm.trans
        ((congrArg cls (show gen^i = a from Subtype.ext hi)).trans ha))
    rw [← hu,map_zsmul,count_gen,zsmul_eq_mul,mul_one,Int.cast_id]

end Sphere

end Parafree.Pro.Homology.Kan

end

/-!
## The class of the composite on the canonical degree-one three-sphere
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Kan

namespace Diagram

variable {α : Type} [LinearOrder α] [Finite α] (D : Diagram α)
  (h : D.presentation.Vanishing) {X : Shape} (hX : X.Reduced)
  (T : Cells.Attaching α Cells.circle X)
  (f : Edge.Fundamental X →* D.presentation.GroupOf)
  (hm : ∀ i, f (Edge.meridian T i) = D.presentation.m (FreeGroup.of i))
  (hl : ∀ i, f (Edge.longitude T i) = D.presentation.longitude i)

def representative := Realization.orrMap (D.presentation.nilIso h)
  (D.presentation.trivial_longitude h) (D.withEdges hX T f hm hl)

/-- A sphere map in the Kan loop model, followed by the Orr construction
on the entire filled exterior. -/
def classOfMap (t : Morph Sphere.S.Loops T.space.Loops) : (Cells.orr α).Positive 1 :=
  ((D.representative h hX T f hm hl).loops.comp t).atGroup 1 Sphere.fundamental

theorem classOfMap_eq (t : Morph Sphere.S.Loops T.space.Loops) :
    D.classOfMap h hX T f hm hl t = D.invariant hX T f hm hl h
      (t.atGroup 1 Sphere.fundamental) :=
  t.at_comp _ _

theorem orr_on_sphere (t : Morph Sphere.S.Loops T.space.Loops) :
    D.classOfMap h hX T f hm hl t = 0 := by
  rw [classOfMap_eq,D.invariant_zero]

theorem null_filler (t : Morph Sphere.S.Loops T.space.Loops) :
    let a := (D.representative h hX T f hm hl).loops.comp t
    ∃ w : (Cells.orr α).Loops 3, (∀ i, i ≤ 2 → d (i+1) w = 1) ∧ d 0 w = a.map 2 Sphere.gen.val := by
  let a := (D.representative h hX T f hm hl).loops.comp t
  exact mem_B.mp ((cls_one (x := a.sphere Sphere.gen)).mp
    (congrArg Additive.toMul (D.orr_on_sphere h hX T f hm hl t)))

end Diagram

end Parafree.Pro.Homology.Orr

end

/-!
## Consistent prescriptions for a contraction on all degenerate simplices
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Contraction

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

/-- Consecutive stages of an extra degeneracy, including the equations
for the ordinary degeneracies. -/
structure Next (a : Step X n) (b : Step X (n+1)) : Prop where
  faces (j : ℕ) (hj : j ≤ n+1) (x : X (n+1)) : d (j+1) (b.t x) = a.t (d j x)
  degens (j : ℕ) (hj : j ≤ n) (x : X n) : b.t (s j x) = s (j+1) (a.t x)

def Prior : {i : ℕ} → Step X i → Prop
  | 0, h => ∀ x, d 1 (h.t x) = 1
  | _+1, h => ∃ a, Next a h

variable {a : Step X n} (ha : Prior a)

include ha in
theorem compatible_lt {i j : ℕ} (h : i < j) (hj : j ≤ n)
    {x y : X n} (he : s i x = s j y) :
    s (i+1) (a.t x) = s (j+1) (a.t y) := by
  cases n with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨b,hb⟩ := ha
      have hl : x = s j (d i y) := by
        rw [← ds (h.le.trans hj) x,he,ds_lt (by omega : i ≤ j) (by omega)]
      have hr : y = s i (d i y) := by
        have hh := congrArg (d (j+2)) he
        rw [ds' hj,ds_gt (by omega : i < j+1) (by omega),hl,ds' (by omega : j ≤ n)] at hh
        exact hh.symm
      conv_lhs => rw [hl,hb.degens _ (by omega)]
      conv_rhs => rw [hr,hb.degens _ (by omega)]
      exact ss (by omega) (by omega) _

include ha in
theorem compatible {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    {x y : X n} (he : s i x = s j y) :
    s (i+1) (a.t x) = s (j+1) (a.t y) := by
  rcases lt_trichotomy i j with h|h|h
  · exact compatible_lt ha h hj he
  · subst j
    rw [show x = y by rw [← ds hi x,← ds hi y,he]]
  · exact (compatible_lt ha h hi he.symm).symm

include ha in
theorem face_on_degenerate {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n+1) (x : X n) :
    d (j+1) (s (i+1) (a.t x)) = a.t (d j (s i x)) := by
  by_cases h : j = i
  · subst j
    rw [ds hi,ds (Nat.succ_le_succ hi)]
  by_cases h' : j = i+1
  · subst j
    rw [ds' hi,ds' (Nat.succ_le_succ hi)]
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨b,hb⟩ := ha
    by_cases hji : j < i
    · cases i with
      | zero => omega
      | succ i =>
        rw [ds_lt (by omega : j+1 ≤ i+1) hi,ds_lt (by omega : j ≤ i) (by omega),
          hb.faces _ (by omega),hb.degens _ (by omega)]
    cases j with
    | zero => omega
    | succ j =>
      rw [ds_gt (by omega : i+1 < j+1) (by omega),ds_gt (by omega : i < j) (by omega),
        hb.faces _ (by omega),hb.degens _ (by omega)]

def Prescription (a : Step X n) (x : X (n+1)) (z : X (n+2)) : Prop :=
  d 0 z = x ∧ (∀ j, j ≤ n+1 → d (j+1) z = a.t (d j x)) ∧
  ∀ i, i ≤ n → ∀ y, x = s i y → z = s (i+1) (a.t y)

include ha in
theorem prescribe [IsFreeGroup (X (n+1))] (he : Z X (n+1) ≤ B X (n+1)) (x : X (n+1)) :
    ∃ z, Prescription a x z := by
  by_cases h : ∃ i, i ≤ n ∧ ∃ y, x = s i y
  · obtain ⟨i,hi,y,rfl⟩ := h
    exact ⟨s (i+1) (a.t y),by rw [ds_lt (Nat.zero_le i) hi,a.left],
      fun j hj => face_on_degenerate ha hi hj y,fun _ hj _ ht => compatible ha hi hj ht⟩
  obtain ⟨u⟩ := trial a
  obtain ⟨b,hb⟩ := extend u he
  exact ⟨b.t x,b.left x,fun _ hj => hb _ hj x,fun i hi y hx => (h ⟨i,hi,y,hx⟩).elim⟩

end Contraction

end Parafree.Pro.Homology.Kan

end

/-!
## An extra degeneracy by homomorphisms on the free loop group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shape

variable (S : Shape) {n : ℕ}

theorem s_letter {i : ℕ} (hi : i ≤ n) (x : S.obj (n+1)) :
    s (X := S.Loops) i (S.letter x) =
      S.letter (S.pull _ (dup_valid (Nat.succ_le_succ hi)) x) := by
  let h := dup_valid (Nat.succ_le_succ hi)
  have he : S.pull _ (lead₀ (dup_valid hi)) x = S.pull _ h x := by
    apply S.congr
    intro k hk
    cases k <;> simp only [lead,dup] <;> split_ifs <;> omega
  have ht : S.pull _ (lead₁ (dup_valid hi)) x =
      S.duplicate (S.pull _ (skip_valid _ 0) (S.pull _ h x)) := by
    rw [duplicate,S.trans,S.trans]
    apply S.congr
    intro k hk
    cases k <;> simp only [lead,Function.comp_apply,skip,dup] <;> split_ifs <;> omega
  refine (S.universal.natural (dup_valid hi) x).trans ?_
  change S.letter _ * (S.letter _)⁻¹ = _
  rw [he,ht,S.erase,inv_one,mul_one]

end Shape

namespace Contraction

variable {S : Shape} {n : ℕ}

theorem coherent_step {a : Step S.Loops n} (ha : Prior a)
    (he : Z S.Loops (n+1) ≤ B S.Loops (n+1)) :
    ∃ b, Next a b := by
  choose v hv using prescribe ha he
  let k := FreeGroup.lift fun j : S.Letters (n+1) => v (FreeGroup.of j)
  have h₀ : (d 0).comp k = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,show k = FreeGroup.lift _ from rfl,FreeGroup.lift_apply_of]
    exact (hv _).1
  have hd (i : ℕ) (hi : i ≤ n+1) : (d (i+1)).comp k = a.t.comp (d i) := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,show k = FreeGroup.lift _ from rfl,FreeGroup.lift_apply_of]
    exact (hv _).2.1 i hi
  have hc (i : ℕ) (hi : i ≤ n+1) (x) : d (i+1) (k x) = a.t (d i x) :=
    DFunLike.congr_fun (hd _ hi) x
  have h1 : v 1 = 1 := by
    rw [(hv 1).2.2 0 (Nat.zero_le _) 1 (map_one _).symm,map_one,map_one]
  have hl (x : S.obj (n+2)) : k (S.letter x) = v (S.letter x) := by
    have eq : k = FreeGroup.lift fun j : S.Letters (n+1) => v (S.letter j.val) := by
      apply FreeGroup.ext_hom
      intro j
      rw [show k = FreeGroup.lift _ from rfl, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, S.letter_of]
    rw [eq]
    exact S.lift_apply (fun x => v (S.letter x)) (by intro y; rw [S.erase,h1]) x
  have hs (i : ℕ) (hi : i ≤ n) : k.comp (s i) = (s (i+1)).comp a.t := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,← S.letter_of,S.s_letter hi,hl,← S.s_letter hi]
    exact (hv _).2.2 i hi _ rfl
  exact ⟨⟨k,DFunLike.congr_fun h₀,fun i j hi hj x => by
    rw [hc _ (hi.trans hj),hc _ hj,dd hi]⟩,hc,fun i hi => DFunLike.congr_fun (hs _ hi)⟩

structure Extra (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] extends System X where
  degen (i j : ℕ) (hj : j ≤ i) (x : X i) : t (i+1) (s j x) = s (j+1) (t i x)

theorem extra (S : Shape) (h : ∀ i, Subsingleton (S.Homotopy i)) :
    Nonempty (Extra S.Loops) := by
  have he (i : ℕ) : Z S.Loops i ≤ B S.Loops i := by
    intro x hx
    have := h i
    exact (cls_one (x := ⟨x,hx⟩)).mp (Subsingleton.elim _ _)
  obtain ⟨p⟩ := paths_of_connected (X := S.Loops) fun x => he 0 (Subgroup.mem_top x)
  let A (i : ℕ) := {a : Step S.Loops i // Prior a}
  have hw (i : ℕ) (a : A i) : ∃ b : A (i+1), Next a.val b.val := by
    obtain ⟨b,hb⟩ := coherent_step a.property (he _)
    exact ⟨⟨b,⟨_,hb⟩⟩,hb⟩
  choose v hv using hw
  let u (i : ℕ) := Nat.rec (motive := A) (⟨initial p,p.right⟩ : A 0) v i
  exact ⟨⟨⟨fun i => (u i).val.t,fun i => (u i).val.left,p.right,
    fun i => (hv i (u i)).faces⟩,fun i => (hv i (u i)).degens⟩⟩

end Contraction

end Parafree.Pro.Homology.Kan

end

/-!
## Simplicial homotopy from an extra degeneracy
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Contraction

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

namespace Extra

variable (b : Extra X)

def slide : (n : ℕ) → ℕ → X n →* X (n+1)
  | n, 0 => b.t n
  | 0, _+1 => 1
  | n+1, j+1 => (s 0).comp ((slide n j).comp (d 0))

theorem start (x : X n) : d 0 (b.slide n 0 x) = x := by rw [slide,b.left]

theorem succ (j : ℕ) (x : X (n+1)) :
    b.slide (n+1) (j+1) x = s 0 (b.slide n j (d 0 x)) := by rw [slide]; rfl

theorem finish (x : X n) : d (n+1) (b.slide n n x) = 1 := by
  induction n with
  | zero => exact b.bottom x
  | succ n ih =>
    rw [b.succ,ds_gt (show 0 < n+1 by omega) (Nat.zero_le _),ih,map_one]

theorem slide_left {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : X (n+1)) :
    d i (b.slide (n+1) (j+1) x) = b.slide n j (d i x) := by
  induction n generalizing i j with
  | zero =>
    rw [show i = 0 by omega,b.succ,ds_zero]
  | succ n ih =>
    rw [b.succ]
    cases i with
    | zero => rw [ds_zero]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          rw [ds_one,b.succ,b.succ,dd (show 0 ≤ 0 by decide)]
        | succ i =>
          rw [ds_gt (show 0 < i+1 by omega) (Nat.zero_le _),
            ih (show i+1 ≤ j by omega) (by omega),b.succ,dd (Nat.zero_le (i+1))]

theorem middle {j : ℕ} (hj : j ≤ n) (x : X (n+1)) :
    d (j+1) (b.slide (n+1) (j+1) x) = d (j+1) (b.slide (n+1) j x) := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega,b.succ,ds_one,slide,slide,b.faces _ _ (by decide)]
  | succ n ih =>
    cases j with
    | zero => rw [b.succ,ds_one,slide,slide,b.faces _ _ (Nat.zero_le _)]
    | succ j =>
      rw [b.succ,b.succ (n := n+1) j x,
        ds_gt (show 0 < j+1 by omega) (Nat.zero_le _),
        ds_gt (show 0 < j+1 by omega) (Nat.zero_le _),ih (by omega)]

theorem slide_right {i j : ℕ} (h : j < i) (hi : i ≤ n+1) (x : X (n+1)) :
    d (i+1) (b.slide (n+1) j x) = b.slide n j (d i x) := by
  induction n generalizing i j with
  | zero =>
    rw [show j = 0 by omega,slide,slide,b.faces _ _ hi]
  | succ n ih =>
    cases j with
    | zero => rw [slide,slide,b.faces _ _ hi]
    | succ j =>
      cases i with
      | zero => omega
      | succ i =>
        rw [b.succ,b.succ,ds_gt (by omega : 0 < i+1) (Nat.zero_le _),
          ih (show j < i by omega) (by omega),dd (Nat.zero_le i)]

theorem lower {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : X n) :
    s i (b.slide n j x) = b.slide (n+1) (j+1) (s i x) := by
  induction n generalizing i j with
  | zero => rw [show i = 0 by omega,b.succ,ds_zero]
  | succ n ih =>
    cases i with
    | zero => rw [b.succ,ds_zero]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [b.succ,b.succ (n := n+1) (j+1) (s (i+1) x),
          ← ss (Nat.zero_le i) (by omega),ih (show i ≤ j by omega) (by omega),
          ds_lt (Nat.zero_le i) (by omega)]

theorem upper {i j : ℕ} (h : j ≤ i) (hi : i ≤ n) (x : X n) :
    s (i+1) (b.slide n j x) = b.slide (n+1) j (s i x) := by
  induction n generalizing i j with
  | zero => rw [show j = 0 by omega,slide,slide,b.degen _ _ hi]
  | succ n ih =>
    cases j with
    | zero => rw [slide,slide,b.degen _ _ hi]
    | succ j =>
      cases i with
      | zero => omega
      | succ i =>
        rw [b.succ,b.succ,← ss (Nat.zero_le (i+1)) hi,ih (show j ≤ i by omega) (by omega),
          ds_lt (Nat.zero_le i) (by omega)]

end Extra

end Contraction

end Parafree.Pro.Homology.Kan

end

/-!
## Translation of the free loop model to mathlib simplicial groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory

namespace OrdinalMaps

theorem expand_delta {n : ℕ} (i : Fin (n+2)) (k : ℕ) (hk : k ≤ n) :
    expand (SimplexCategory.δ i) k = skip i.val k := by
  let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have he : clipIndex ⦋n⦌ k = j := Fin.ext (min_eq_left hk)
  rw [expand,he]
  change (i.succAbove j).val = _
  unfold skip
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rename_i h
    rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ j.castSucc from Nat.le_of_not_gt h)]
    rfl

theorem expand_sigma {n : ℕ} (i : Fin (n+1)) (k : ℕ) (hk : k ≤ n+1) :
    expand (SimplexCategory.σ i) k = dup i.val k := by
  let j : Fin (n+2) := ⟨k,Nat.lt_succ_of_le hk⟩
  have he : clipIndex ⦋n+1⦌ k = j := Fin.ext (min_eq_left hk)
  rw [expand,he]
  change (i.predAbove j).val = _
  unfold dup
  split
  · rename_i h
    rw [Fin.predAbove_of_le_castSucc _ _ h]
    rfl
  · rename_i h
    rw [Fin.predAbove_of_castSucc_lt _ _ (show i.castSucc < j from Nat.lt_of_not_ge h)]
    rfl

end OrdinalMaps

open OrdinalMaps

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
    [Simplicial X] [Simplicial Y] [Simplicial W] {n : ℕ}

def toGrp (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] :
    SimplicialObject GrpCat.{0} where
  obj n := GrpCat.of (X n.unop.len)
  map u := GrpCat.ofHom (res _ (expand u.unop))
  map_id n := by
    apply GrpCat.ext
    intro x
    exact res_id (fun _ hi => min_eq_left hi) x
  map_comp u v := by
    apply GrpCat.ext
    intro x
    exact (res_eq (fun i _ => expand_comp v.unop u.unop i) x).trans
      (res_comp (bounded u.unop) (bounded v.unop) x).symm

theorem delta (i : Fin (n+2)) :
    (toGrp X).δ i = GrpCat.ofHom (d (X := X) (n := n) i.val) := by
  apply GrpCat.ext
  exact fun x => res_eq (expand_delta i) x

theorem sigma (i : Fin (n+1)) :
    (toGrp X).σ i = GrpCat.ofHom (s (X := X) (n := n) i.val) := by
  apply GrpCat.ext
  exact fun x => res_eq (expand_sigma i) x

def Morph.asNat (f : Morph X Y) : toGrp X ⟶ toGrp Y where
  app i := GrpCat.ofHom (f.map i.unop.len)
  naturality _ _ u := GrpCat.ext fun x => f.natural (bounded u.unop) x

theorem Morph.asNat_comp (g : Morph Y W) (f : Morph X Y) :
    (g.comp f).asNat = f.asNat ≫ g.asNat := rfl

def zeroMap (X Y : ℕ → Type) [∀ i, Group (X i)] [∀ i, Group (Y i)]
    [Simplicial X] [Simplicial Y] : toGrp X ⟶ toGrp Y where
  app i := GrpCat.ofHom (1 : X i.unop.len →* Y i.unop.len)
  naturality _ _ u := by
    apply GrpCat.ext
    intro x
    exact (map_one ((toGrp Y).map u).hom).symm

theorem zero_comp (p : toGrp Y ⟶ toGrp W) : zeroMap X Y ≫ p = zeroMap X W := by
  apply NatTrans.ext
  funext i
  apply GrpCat.ext
  intro x
  exact map_one (p.app i).hom

theorem comp_zero (p : toGrp X ⟶ toGrp Y) : p ≫ zeroMap Y W = zeroMap X W := by
  apply NatTrans.ext
  funext i
  apply GrpCat.ext
  intro x
  rfl

end Parafree.Pro.Homology.Kan

end

/-!
## A simplicial contraction in the category of groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory

namespace Contraction

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
    [Simplicial X] [Simplicial Y] [Simplicial W]

def Extra.homotopy (b : Extra X) :
    SimplicialObject.Homotopy (zeroMap X X) (𝟙 (toGrp X)) where
  h {n} i := GrpCat.ofHom (b.slide n i.val)
  h_zero_comp_δ_zero n := by
    rw [delta]
    exact GrpCat.ext fun x => b.start x
  h_last_comp_δ_last n := by
    rw [delta]
    exact GrpCat.ext fun x => b.finish x
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    rw [delta,delta]
    exact GrpCat.ext fun x => b.slide_left (i := i.val) (j := j.val) hij
      (Nat.le_of_lt_succ j.isLt) x
  h_succ_comp_δ_castSucc_succ j := by
    rw [delta]
    exact GrpCat.ext fun x => b.middle (Nat.le_of_lt_succ j.isLt) x
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    rw [delta,delta]
    exact GrpCat.ext fun x => b.slide_right (j := j.val) (i := i.val) hji
      (Nat.le_of_lt_succ i.isLt) x
  h_comp_σ_castSucc_of_le i j hij := by
    rw [sigma,sigma]
    exact GrpCat.ext fun x => b.lower (i := i.val) (j := j.val) hij
      (Nat.le_of_lt_succ j.isLt) x
  h_comp_σ_succ_of_lt i j hji := by
    rw [sigma,sigma]
    exact GrpCat.ext fun x => b.upper (i := i.val) (j := j.val) hji
      (Nat.le_of_lt_succ i.isLt) x

def Contracted (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] : Prop :=
  Nonempty (SimplicialObject.Homotopy (zeroMap X X) (𝟙 (toGrp X)))

theorem of_trivial (S : Shape) (h : ∀ i, Subsingleton (S.Homotopy i)) : Contracted S.Loops :=
  ⟨(extra S h).some.homotopy⟩

theorem null (hc : Contracted Y) (f : Morph X Y) (g : Morph Y W) :
    Nonempty (SimplicialObject.Homotopy (zeroMap X W) (g.comp f).asNat) := by
  obtain ⟨h⟩ := hc
  have t := (h.precomp f.asNat).postcomp g.asNat
  rw [Category.comp_id,comp_zero,zero_comp] at t
  exact ⟨t⟩

end Contraction

end Parafree.Pro.Homology.Kan

end

/-!
## A nullhomotopy of the entire representative in the simplicial loop model
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Kan Kan.Contraction CategoryTheory

namespace Realization

variable {α G : Type} [Group G] {m : FreeGroup α →* G} {l : α → G}
    [Finite α] [Group.FG G] (h : Stages m) (hl : ∀ i n, l i ∈ lowerCentral G n)
    (E : Based m l) (hn : Subgroup.normalClosure (Set.range m) = ⊤)

include hn in
theorem smaller_contractible : Contracted (Cells.K (labels h)).Loops :=
  of_trivial _ (small_pi h hn)

include hn in
theorem nullhomotopy :
    Nonempty (SimplicialObject.Homotopy
      (zeroMap E.filled.Loops (Cells.orr α).Loops) (orrMap h hl E).loops.asNat) := by
  rw [factor,Shape.Map.loops_comp]
  exact Contraction.null (smaller_contractible h hn) _ _

end Realization

namespace Diagram

variable {α : Type} [LinearOrder α] [Finite α] (D : Diagram α)
  (h : D.presentation.Vanishing) {X : Shape} (hX : X.Reduced)
  (T : Cells.Attaching α Cells.circle X)
  (f : Edge.Fundamental X →* D.presentation.GroupOf)
  (hm : ∀ i, f (Edge.meridian T i) = D.presentation.m (FreeGroup.of i))
  (hl : ∀ i, f (Edge.longitude T i) = D.presentation.longitude i)

/-- The map of the filled exterior becomes null already in simplicial
groups, before taking its effect on the fundamental three-sphere. -/
theorem orr_homotopy :
    Nonempty (SimplicialObject.Homotopy (zeroMap T.space.Loops (Cells.orr α).Loops)
      (D.representative h hX T f hm hl).loops.asNat) :=
  Realization.nullhomotopy (D.presentation.nilIso h) (D.presentation.trivial_longitude h)
    (D.withEdges hX T f hm hl) D.presentation.normally

theorem sphere_nullhomotopy (t : Morph Sphere.S.Loops T.space.Loops) :
    Nonempty (SimplicialObject.Homotopy (zeroMap Sphere.S.Loops (Cells.orr α).Loops)
      ((D.representative h hX T f hm hl).loops.comp t).asNat) := by
  obtain ⟨v⟩ := D.orr_homotopy h hX T f hm hl
  have hv := v.precomp t.asNat
  rw [comp_zero] at hv
  exact ⟨hv⟩

end Diagram

end Parafree.Pro.Homology.Orr

end
