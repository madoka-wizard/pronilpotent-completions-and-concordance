module

public import Parafree.ProOver
public import Parafree.WeightAxis
public import Parafree.SeriesIntegral
public import Mathlib.Tactic.Group
public import Parafree.SeparateTerms
public import Parafree.PrimeCoefficients
public import Parafree.CoherentKernel
public import Parafree.ProResidual
public import Parafree.ProShared
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A central infinite cyclic layer in an arbitrary group
-/

noncomputable section

namespace Parafree.Fractions

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H J N K : Subgroup G} {x y : D}

/-- A central layer in the indicated ambient group, with a choice of orientation. -/
structure CyclicStep (H J : Subgroup G) extends Layer H J ℤ where
  lower : H.Normal
  upper : J.Normal
  lift : G
  mem : lift ∈ J
  value : deg lift = 1
  fixed : ∀ s g, g ∈ J → deg (s*g*s⁻¹) = deg g

namespace CyclicStep

variable (A : CyclicStep H J)

def char : J →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (A.deg g.val)
  map_one' := by change Multiplicative.ofAdd (A.deg 1) = _;rw [A.toLayer.one];rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (A.deg (x.val*y.val)) = _
    rw [A.prod _ x.property _ y.property];rfl

theorem degree (n : ℤ) : A.deg (A.lift^n) = n := by
  have he := congrArg Multiplicative.toAdd (map_zpow A.char (⟨_,A.mem⟩ : J) n)
  rw [toAdd_zpow,zsmul_eq_mul] at he
  change A.deg (A.lift ^ n) = n * A.deg A.lift at he
  rwa [A.value,mul_one] at he

theorem onto : Function.Surjective A.char := by
  intro n
  exact ⟨⟨_,J.zpow_mem A.mem n.toAdd⟩,Multiplicative.toAdd.injective (A.degree n.toAdd)⟩

theorem ker_iff (a : J) : a ∈ A.char.ker ↔ a.val ∈ H := by
  rw [MonoidHom.mem_ker,← Multiplicative.toAdd.injective.eq_iff]
  exact A.ker _ a.property

theorem ker_map : A.char.ker.map J.subtype = H := by
  ext g
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (A.ker_iff a).mp ha
  exact fun h => ⟨⟨g,A.le h⟩,(A.ker_iff _).mpr h,rfl⟩

theorem growth : VirtAb (J ⧸ A.char.ker) := by
  refine ⟨⊤,inferInstance,fun a _ b _ => ?_⟩
  apply (QuotientGroup.quotientKerEquivOfSurjective A.char A.onto).injective
  rw [map_mul,map_mul,mul_comm]

include A in
theorem ore [H.Normal] (hi : Independent σ H) : LeftOre (polynomials σ H J) := by
  let t (i : Multiplicative ℤ) := A.lift^i.toAdd
  have ht (i) : t i ∈ J := J.zpow_mem A.mem _
  have hv : VirtAb (Multiplicative ℤ) :=
    ⟨⊤,inferInstance,fun a _ b _ => mul_comm a b⟩
  refine poly_left_ore hi hv.smallGrowth ht ?_ ?_ ?_
  · intro g hg
    exact ⟨Multiplicative.ofAdd (A.deg g),(A.toLayer.eq hg (ht _)).mp (A.degree _).symm⟩
  · intro i j h
    have e := (A.toLayer.eq (ht i) (ht j)).mpr h
    apply Multiplicative.toAdd.injective
    simpa only [t,A.degree] using e
  intro i j
  apply (A.toLayer.eq (J.mul_mem (ht i) (ht j)) (ht (i*j))).mp
  rw [A.prod _ (ht i) _ (ht j)]
  simp only [t,A.degree,toAdd_mul]

include A in
theorem over (hi : Independent σ H) : Independent σ J := by
  letI := A.lower
  exact Pro.independent_of_ore hi (A.ore hi) A.le

abbrev res (σ : G →* D) (J : Subgroup G) := σ.comp J.subtype

def axis (hi : Independent σ H) : Axis (res σ J) A.char.ker ⊤ ℤ where
  le := le_top
  deg g := A.deg g.val
  prod a _ b _ := A.prod _ a.property _ b.property
  ker a _ := (A.ker _ a.property).trans (A.ker_iff a).symm
  independent := by
    apply Independent.pullback J.subtype
    · rw [Subgroup.ker_subtype];exact bot_le
    rw [A.ker_map]
    exact hi
  growth := A.growth

theorem ker_hull : hull (res σ J) A.char.ker = hull σ H := by
  rw [res,hull_comp,A.ker_map]

theorem top_hull : hull (res σ J) ⊤ = hull σ J := by
  rw [res,hull_comp,← MonoidHom.range_eq_map,Subgroup.range_subtype]

def restrict (B : Coeff σ H) : Coeff (res σ J) A.char.ker where
  ring := B.ring
  group h := B.group ((A.ker_iff _).mp h)
  stable g _ h := B.stable g.val h
  le := by rw [ker_hull];exact B.le

end CyclicStep

end Parafree.Fractions

end

/-!
## Ambient conjugation on the restricted Hahn expansion
-/

noncomputable section

namespace Parafree.Fractions

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H J N K : Subgroup G} {x y : D}

namespace CyclicStep

open HahnSeries

attribute [local instance] Skew.division

variable (A : CyclicStep H J) (hi : Independent σ H)

theorem top (hx : x ∈ hull σ J) : x ∈ hull (res σ J) ⊤ := by
  rwa [top_hull]

theorem bottom (hx : x ∈ hull σ H) : x ∈ hull (res σ J) A.char.ker := by
  rwa [ker_hull]

theorem exp_act {g : G} (hg : g ∈ J) :
    (A.axis hi).exp (σ g) = single (A.deg g) (σ g) :=
  (A.axis hi).act (g := ⟨g,hg⟩) (Subgroup.mem_top _)

theorem conjugate (s : G) (hx : x ∈ hull σ J) :
    (A.axis hi).exp (conj σ s x) = Axis.onSeries (conj σ s) ((A.axis hi).exp x) := by
  letI := A.upper
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨t,ht,rfl⟩ := h
    rw [conj_act,A.exp_act hi (A.upper.conj_mem t ht s),A.fixed _ _ ht,
      A.exp_act hi ht,Axis.on_single,conj_act]
  | one =>
    rw [_root_.map_one,(A.axis hi).scalar (one_mem _),Axis.on_single,_root_.map_one (conj σ s)]
  | neg _ h ih =>
    rw [_root_.map_neg,(A.axis hi).neg (top (conj_mem s h)),ih,(A.axis hi).neg (top h),
      _root_.map_neg]
  | add _ _ h k ih ik =>
    rw [_root_.map_add,(A.axis hi).add (top (conj_mem s h)) (top (conj_mem s k)),
      ih,ik,(A.axis hi).add (top h) (top k),_root_.map_add]
  | mul _ _ h k ih ik =>
    rw [_root_.map_mul,(A.axis hi).mul (top (conj_mem s h)) (top (conj_mem s k)),
      ih,ik,(A.axis hi).mul (top h) (top k),_root_.map_mul]
  | inv _ h ih =>
    rw [map_inv₀,(A.axis hi).inverse (top (conj_mem s h)),ih,(A.axis hi).inverse (top h),map_inv₀]

abbrev take := (A.axis hi).take

theorem take_conjugate (s : G) (hx : x ∈ hull σ J) :
    A.take hi (conj σ s x) = conj σ s (A.take hi x) := by
  rw [take,Axis.take,A.conjugate hi s hx]
  rfl

theorem take_act {g : G} (hg : g ∈ J) [Decidable (g ∈ H)] :
    A.take hi (σ g) = if g ∈ H then σ g else 0 := by
  rw [take,Axis.take,A.exp_act hi hg,coeff_single]
  simp only [eq_comm (a := (0:ℤ)),A.ker _ hg]

theorem take_into (hx : x ∈ hull σ J) : A.take hi x ∈ hull σ H := by
  rw [← A.ker_hull]
  exact (A.axis hi).take_into (top hx)

def Test (B : Coeff σ H) (x : D) : Prop :=
  x ∈ hull σ J ∧ (A.axis hi).Fits (A.restrict B) x

variable {A hi} {B C : Coeff σ H}

theorem test_iff : A.Test hi B x ↔
    x ∈ hull σ J ∧ ∀ g ∈ J, A.take hi (x * σ g⁻¹) ∈ B.ring := by
  constructor
  · intro h
    exact ⟨h.1,fun g hg => ((A.axis hi).fits_iff _ (top h.1)).mp h.2 ⟨g,hg⟩ (Subgroup.mem_top _)⟩
  rintro ⟨hx,h⟩
  exact ⟨hx,((A.axis hi).fits_iff _ (top hx)).mpr (fun g _ => h _ g.property)⟩

theorem Test.stable (s : G) (hx : A.Test hi B x) : A.Test hi B (conj σ s x) := by
  letI := A.upper
  refine test_iff.mpr ⟨conj_mem _ hx.1,fun g hg => ?_⟩
  have ht := A.upper.conj_mem g hg s⁻¹
  have hh := B.stable s ((test_iff.mp hx).2 _ ht)
  rw [← A.take_conjugate hi s (mul_mem hx.1 (in_hull (J.inv_mem ht))),
      _root_.map_mul,conj_act] at hh
  rwa [show s * (s⁻¹ * g * (s⁻¹)⁻¹)⁻¹ * s⁻¹ = g⁻¹ by group] at hh

theorem Test.raise (hle : B.ring ≤ C.ring) (hx : A.Test hi B x) : A.Test hi C x :=
  test_iff.mpr ⟨hx.1,fun g hg => hle ((test_iff.mp hx).2 _ hg)⟩

theorem Test.constant (hx : A.Test hi B x) : A.take hi x ∈ B.ring := by
  simpa only [inv_one,_root_.map_one,mul_one] using (test_iff.mp hx).2 1 J.one_mem

end CyclicStep

end Parafree.Fractions

end

/-!
## Integral coefficient rings and the leading coefficient on a central layer
-/

noncomputable section

namespace Parafree.Fractions

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H J N K : Subgroup G} {x y : D}

namespace CyclicStep

attribute [local instance] Skew.division

variable (A : CyclicStep H J) (hi : Independent σ H) (B : Coeff σ H)

theorem test_act {g : G} (hg : g ∈ J) : A.Test hi B (σ g) :=
  ⟨in_hull hg,(A.axis hi).fits_act (A.restrict B) (g := ⟨g,hg⟩) (Subgroup.mem_top _)⟩

def next : Coeff σ J where
  ring :=
    { carrier := {x | A.Test hi B x}
      one_mem' := by
        change A.Test hi B 1
        simpa only [map_one] using A.test_act hi B J.one_mem
      zero_mem' := ⟨zero_mem _,(A.axis hi).fits_scalar (B := A.restrict B) B.ring.zero_mem⟩
      add_mem' := by
        intro x y h k
        refine ⟨add_mem h.1 k.1,?_⟩
        rw [Axis.Fits,(A.axis hi).add (top h.1) (top k.1)]
        exact Skew.Grade.Good.add h.2 k.2
      neg_mem' := by
        intro x h
        refine ⟨neg_mem h.1,?_⟩
        rw [Axis.Fits,(A.axis hi).neg (top h.1)]
        exact Skew.Grade.Good.neg h.2
      mul_mem' := by
        intro x y h k
        refine ⟨mul_mem h.1 k.1,?_⟩
        rw [Axis.Fits,(A.axis hi).mul (top h.1) (top k.1)]
        exact Skew.Grade.Good.mul h.2 k.2 }
  group := A.test_act hi B
  stable := fun g _ hx => Test.stable g hx
  le := fun _ h => h.1

theorem take_terms {S : Set G} (hx : Terms σ S x) (hS : S ⊆ J) :
    Terms σ (S ∩ H) (A.take hi x) := by
  classical
  induction hx with
  | zero => rw [take,Axis.take_zero];exact .zero
  | add h k h₁ h₂ =>
    rw [take,(A.axis hi).take_add (top (h.mem_hull hS)) (top (k.mem_hull hS))]
    exact .add h₁ h₂
  | @term g n hg =>
    rw [take,(A.axis hi).take_smul (top (in_hull (hS hg))) (natCast_mem _ n),← take,
      A.take_act hi (hS hg)]
    split
    · exact .term n ⟨hg,by assumption⟩
    rw [mul_zero]
    exact .zero

theorem lead (hx : x ∈ hull σ J) (hne : x ≠ 0) :
    ∃ g ∈ J, A.deg g = ((A.axis hi).exp x).order := by
  obtain ⟨g,_,he,_⟩ := (A.axis hi).lead (top hx) hne
  exact ⟨g,g.property,he⟩

variable {A hi B}

theorem Test.inverse (hx : A.Test hi B x) (hn : x ≠ 0) {g : G} (hg : g ∈ J)
    (he : A.deg g = ((A.axis hi).exp x).order)
    (hu : (A.take hi (x * σ g⁻¹))⁻¹ ∈ B.ring) : A.Test hi B x⁻¹ :=
  ⟨inv_mem hx.1,Axis.fits_inv (top hx.1) hn hx.2 (g := ⟨g,hg⟩) (Subgroup.mem_top _) he hu⟩

end CyclicStep

end Parafree.Fractions

end

/-!
## Finite flags and iterated rings of integral coefficients
-/

noncomputable section

namespace Parafree.Fractions

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H J N K : Subgroup G} {x y : D}

/-- A finite chain from the first subgroup down to the second one. -/
inductive CyclicFlag : Subgroup G → Subgroup G → Type u where
  | nil (J : Subgroup G) : CyclicFlag J J
  | step {H J N : Subgroup G} : CyclicStep H J → CyclicFlag H N → CyclicFlag J N

namespace CyclicFlag

theorem le (F : CyclicFlag J N) : N ≤ J := by
  induction F with
  | nil => exact le_rfl
  | step A _ ih => exact ih.trans A.le

def append (B : CyclicFlag N K) : {J : Subgroup G} → CyclicFlag J N → CyclicFlag J K
  | _, .nil _ => B
  | _, .step A F => .step A (append B F)

theorem over (F : CyclicFlag J N) (hi : Independent σ N) : Independent σ J := by
  induction F with
  | nil => exact hi
  | step A _ ih => exact A.over (ih hi)

def push (hi : Independent σ N) (B : Coeff σ N) :
    {J : Subgroup G} → CyclicFlag J N → Coeff σ J
  | _, .nil _ => B
  | _, .step A F => A.next (F.over hi) (push hi B F)

theorem extend (hi : Independent σ N) (hk : Independent σ K) (B : Coeff σ N)
    (C : Coeff σ K) (T : CyclicFlag N K) (h : B.ring ≤ (T.push hk C).ring)
    (F : CyclicFlag J N) :
    (F.push hi B).ring ≤ ((T.append F).push hk C).ring := by
  induction F with
  | nil => exact h
  | step A F ih =>
    rw [append,push,push]
    intro x hx
    exact CyclicStep.Test.raise (ih hi B T h) hx

def proj (hi : Independent σ N) :
    {J : Subgroup G} → CyclicFlag J N → D → D
  | _, .nil _, x => x
  | _, .step A F, x => proj hi F (A.take (F.over hi) x)

theorem proj_ring (F : CyclicFlag J N) (hi : Independent σ N)
    (B : Coeff σ N) (hx : x ∈ (F.push hi B).ring) : F.proj hi x ∈ B.ring := by
  induction F generalizing x with
  | nil => exact hx
  | step A F ih =>
    rw [proj]
    exact ih hi B (CyclicStep.Test.constant hx)

theorem proj_zero (F : CyclicFlag J N) (hi : Independent σ N) : F.proj hi 0 = 0 := by
  induction F with
  | nil => rfl
  | step A F ih => rw [proj,CyclicStep.take,Axis.take_zero,ih]

theorem proj_add (F : CyclicFlag J N) (hi : Independent σ N)
    (hx : x ∈ hull σ J) (hy : y ∈ hull σ J) :
    F.proj hi (x+y) = F.proj hi x + F.proj hi y := by
  induction F generalizing x y with
  | nil => rfl
  | step A F ih =>
    rw [proj,proj,proj,CyclicStep.take,Axis.take_add _ (CyclicStep.top hx) (CyclicStep.top hy)]
    exact ih hi (A.take_into (F.over hi) hx) (A.take_into (F.over hi) hy)

open scoped Classical in
theorem proj_monomial (F : CyclicFlag J N) (hi : Independent σ N) {g : G}
    (hg : g ∈ J) (hx : x ∈ hull σ N) :
    F.proj hi (x * σ g) = if g ∈ N then x * σ g else 0 := by
  classical
  induction F with
  | nil => rw [proj,if_pos hg]
  | @step H J N A F ih =>
    have hh := A.bottom (hull_mono F.le hx)
    rw [proj,CyclicStep.take,Axis.take_smul _ (CyclicStep.top (in_hull hg)) hh,
      ← CyclicStep.take,A.take_act _ hg]
    by_cases hm : g ∈ H
    · rw [if_pos hm];exact ih hi hm hx
    rw [if_neg hm,mul_zero,proj_zero,if_neg (fun h => hm (F.le h))]

end CyclicFlag

end Parafree.Fractions

end

/-!
## Reconstruction from a finite sum of normalized coset components
-/

noncomputable section

namespace Parafree.Fractions

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H J N K : Subgroup G} {x y : D}

namespace CyclicFlag

variable [N.Normal]

theorem finite_sum (F : CyclicFlag (⊤ : Subgroup G) N) (hi : Independent σ N)
    (r : (G ⧸ N) → G) (hr : ∀ i, QuotientGroup.mk' N (r i) = i)
    (hx : Poly σ N ⊤ x) :
    ∃ T : Finset (G ⧸ N), ∀ U : Finset (G ⧸ N), T ⊆ U →
      ∑ i ∈ U, F.proj hi (x * σ (r i)⁻¹) * σ (r i) = x := by
  classical
  let q := QuotientGroup.mk' N
  induction hx with
  | zero =>
    exact ⟨∅,fun _ _ => by simp only [zero_mul,proj_zero,Finset.sum_const_zero]⟩
  | @single g a _ ha =>
    refine ⟨{q g},fun U hu => ?_⟩
    have hc (i) : g * (r i)⁻¹ ∈ N ↔ q g = i := by
      rw [← QuotientGroup.eq_one_iff]
      change q (g * (r i)⁻¹) = 1 ↔ _
      rw [map_mul,map_inv,mul_inv_eq_one,hr]
    rw [Finset.sum_eq_single_of_mem (q g) (hu (Finset.mem_singleton_self _))]
    · rw [mul_assoc,← map_mul,F.proj_monomial hi (Subgroup.mem_top _) ha,
        if_pos ((hc _).mpr rfl),mul_assoc,← map_mul,inv_mul_cancel_right]
    intro i _ hne
    rw [mul_assoc,← map_mul,F.proj_monomial hi (Subgroup.mem_top _) ha,
      if_neg (mt (hc i).mp (Ne.symm hne)),zero_mul]
  | @add a b ha hb ia ib =>
    obtain ⟨S,hS⟩ := ia
    obtain ⟨T,hT⟩ := ib
    refine ⟨S ∪ T,fun U hu => ?_⟩
    have he (i) : F.proj hi ((a+b)*σ (r i)⁻¹) =
        F.proj hi (a*σ (r i)⁻¹) + F.proj hi (b*σ (r i)⁻¹) := by
      rw [add_mul]
      exact F.proj_add hi
        (mul_mem (ha.mem_hull le_top) (in_hull (Subgroup.mem_top _))) (mul_mem (hb.mem_hull le_top) (in_hull (Subgroup.mem_top _)))
    simp only [he]
    simp only [add_mul,Finset.sum_add_distrib]
    rw [hS U (Finset.subset_union_left.trans hu),hT U (Finset.subset_union_right.trans hu)]

omit [N.Normal] in
theorem integral_const (F : CyclicFlag J N) (hi : Independent σ N) (B : Coeff σ N)
    (hx : x ∈ (F.push hi B).ring) {g : G} (hg : g ∈ J) :
    F.proj hi (x * σ g⁻¹) ∈ B.ring :=
  F.proj_ring hi B (mul_mem hx ((F.push hi B).group (J.inv_mem hg)))

theorem intersection (F : CyclicFlag (⊤ : Subgroup G) N) (hi : Independent σ N)
    (B : Coeff σ N) (C : Subring D) (hc : B.ring ≤ C)
    (hg : ∀ g, σ g ∈ C) (hx : x ∈ (F.push hi B).ring) (hy : Poly σ N ⊤ x) : x ∈ C := by
  choose r hr using QuotientGroup.mk'_surjective N
  obtain ⟨T,hT⟩ := F.finite_sum hi r hr hy
  rw [← hT T (Finset.Subset.refl _)]
  exact C.sum_mem (fun i _ =>
    C.mul_mem (hc (F.integral_const hi B hx (Subgroup.mem_top _))) (hg _))

end CyclicFlag

end Parafree.Fractions

end

/-!
## Refining the last term of a finite cyclic flag
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K : Subgroup G} {x y : M.D}

/-- The subgroups allowed at the end of a flag need not include its individual layers. -/
structure Refinement (M : Model G p) where
  prime : p.Prime
  admissible : Subgroup G → Prop
  normal : ∀ {N}, admissible N → N.Normal
  independent : ∀ {N}, admissible N → Independent M.act N
  top : admissible ⊤
  separate : ∀ {J}, admissible J → ∀ S : Set G, S.Finite →
    ∃ N, admissible N ∧ Nonempty (CyclicFlag J N) ∧ Apart N S

namespace Refinement

variable (R : Refinement M)

def base (h : R.admissible N) : Coeff M.act N :=
  letI := R.normal h
  M.base R.prime N

def coeff (h : R.admissible N) (F : CyclicFlag J N) :=
  F.push (R.independent h) (R.base h)

abbrev ring (h : R.admissible N) (F : CyclicFlag J N) : Subring M.D := (R.coeff h F).ring

theorem mem_base (h : R.admissible J) :
    x ∈ R.ring h (.nil J) ↔ Terms M.act J x := M.on_iff R.prime _

theorem mem_next (h : R.admissible N) (A : CyclicStep H J) (F : CyclicFlag H N) :
    x ∈ R.ring h (.step A F) ↔ A.Test (F.over (R.independent h)) (R.coeff h F) x := by
  rfl

theorem terms (h : R.admissible N) (F : CyclicFlag J N) {S : Set G} (hx : Terms M.act S x)
    (hs : S ⊆ J) : x ∈ R.ring h F :=
  hx.into fun _ hg => (R.coeff h F).group (hs hg)

theorem enlarge (h : R.admissible N) (F : CyclicFlag J N) (h' : R.admissible K)
    (T : CyclicFlag N K) : R.ring h F ≤ R.ring h' (T.append F) := by
  apply CyclicFlag.extend
  intro x hx
  exact R.terms h' T ((R.mem_base h).mp hx) (Set.Subset.refl _)

theorem inv_terms (h : R.admissible N) (F : CyclicFlag J N) {S : Set G}
    (hS : S ⊆ J) (hs : Apart N S) (hx : Terms M.act S x) :
    x⁻¹ ∈ R.ring h F := by
  induction F generalizing S x with
  | nil J =>
    by_cases hn : x = 0
    · rw [hn,inv_zero];exact zero_mem _
    obtain ⟨g,hg⟩ := hx.nonempty hn
    obtain ⟨a,rfl⟩ := hx.one_term (g := g)
      (fun t ht => hs t ht g hg (J.mul_mem (hS ht) (J.inv_mem (hS hg))))
    exact M.inv_monomial R.prime _ a (hS hg)
  | @step H J N A F ih =>
    by_cases hn : x = 0
    · rw [hn,inv_zero];exact zero_mem _
    have ht := (R.mem_next h A F).mp (R.terms h _ hx hS)
    obtain ⟨g,hg,he⟩ := A.lead (F.over (R.independent h)) ht.1 hn
    refine (R.mem_next h A F).mpr (ht.inverse hn hg he ?_)
    have hsub : ((fun t => t*g⁻¹) '' S) ⊆ J := by
      rintro _ ⟨t,ha,rfl⟩
      exact J.mul_mem (hS ha) (J.inv_mem hg)
    have hc := A.take_terms (F.over (R.independent h)) (hx.right g⁻¹) hsub
    exact ih h Set.inter_subset_right ((hs.right g⁻¹).subset Set.inter_subset_left) hc

end Refinement

end Parafree.Fractions

end

/-!
## Integrality for finitely many elements of the division closure
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K : Subgroup G} {x y : M.D}

namespace Refinement

variable (R : Refinement M)

def Eventually (J : Subgroup G) (P : Subring M.D → Prop) : Prop :=
  ∀ {N} (h : R.admissible N) (F : CyclicFlag J N),
    ∃ K, ∃ h' : R.admissible K, ∃ T : CyclicFlag J K,
      R.ring h F ≤ R.ring h' T ∧ P (R.ring h' T)

theorem inv_deeper (h : R.admissible N) (F : CyclicFlag J N) (hx : x ∈ R.ring h F) :
    ∃ K, ∃ h' : R.admissible K, ∃ T : CyclicFlag J K,
      R.ring h F ≤ R.ring h' T ∧ x⁻¹ ∈ R.ring h' T := by
  induction F generalizing x with
  | nil J =>
    obtain ⟨S,hS,hsub,hx'⟩ := ((R.mem_base h).mp hx).finite
    obtain ⟨K,h',⟨T⟩,ht⟩ := R.separate h S hS
    exact ⟨K,h',T,R.enlarge h (.nil J) h' T,R.inv_terms h' T hsub ht hx'⟩
  | @step H J N A F ih =>
    by_cases hn : x = 0
    · exact ⟨N,h,.step A F,le_rfl,by rw [hn,inv_zero];exact zero_mem _⟩
    have hu := (R.mem_next h A F).mp hx
    obtain ⟨g,hg,he⟩ := A.lead (F.over (R.independent h)) hu.1 hn
    obtain ⟨K,h',T,hle,hc⟩ := ih h ((CyclicStep.test_iff.mp hu).2 g hg)
    have hle' : R.ring h (.step A F) ≤ R.ring h' (.step A T) :=
      fun _ hh => (R.mem_next h' A T).mpr
        (CyclicStep.Test.raise hle ((R.mem_next h A F).mp hh))
    exact ⟨K,h',.step A T,hle',(R.mem_next h' A T).mpr
      (((R.mem_next h' A T).mp (hle' hx)).inverse hn hg he hc)⟩

theorem eventual (hx : x ∈ hull M.act J) : R.Eventually J (fun S => x ∈ S) := by
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    exact fun {N} h F => ⟨N,h,F,le_rfl,(R.coeff h F).group hg⟩
  | one => exact fun {N} h F => ⟨N,h,F,le_rfl,one_mem _⟩
  | neg _ _ ih =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    exact ⟨K,h',T,hle,neg_mem hx⟩
  | inv _ _ ih =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := R.inv_deeper h' T hx
    exact ⟨L,h'',U,hle.trans hle',hy⟩
  | add _ _ _ _ ih ik =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := ik h' T
    exact ⟨L,h'',U,hle.trans hle',add_mem (hle' hx) hy⟩
  | mul _ _ _ _ ih ik =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := ik h' T
    exact ⟨L,h'',U,hle.trans hle',mul_mem (hle' hx) hy⟩

theorem cover {S : Set M.D} (hs : S.Finite) (hh : S ⊆ hull M.act J) :
    R.Eventually J (fun W => S ⊆ W) := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact fun {N} h F => ⟨N,h,F,le_rfl,Set.empty_subset _⟩
  | @insert x S _ _ ih =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := R.eventual (hh (Set.mem_insert _ _)) h F
    obtain ⟨L,h'',U,hle',hy⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hh) h' T
    exact ⟨L,h'',U,hle.trans hle',Set.insert_subset (hle' hx) hy⟩

include R in
theorem range_le (C : Subring M.D) (hc : ∀ g, M.act g ∈ C) : M.ρ.range ≤ C := by
  have : NeZero p := ⟨R.prime.ne_zero⟩
  rintro _ ⟨z,rfl⟩
  induction z using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | single g a =>
    have he : MonoidAlgebra.single g a = (a.val : GroupRing G p) * regular G p g := by
      rw [MonoidAlgebra.natCast_def,MonoidAlgebra.of_apply,MonoidAlgebra.single_mul_single,
        ZMod.natCast_zmod_val,one_mul,mul_one]
    rw [he,map_mul,map_natCast]
    exact mul_mem (natCast_mem _ _) (hc g)

include R in
/-- The finite division lemma in the form of (9), with the coefficient ring enlarged. -/
theorem finite_division {S : Set M.D} (hs : S.Finite) (hh : S ⊆ hull M.act ⊤) :
    ∃ N : Subgroup G, ∃ _ : N.Normal, Nonempty (CyclicFlag ⊤ N) ∧
      ∃ C : Subring M.D, M.ρ.range ≤ C ∧ S ⊆ C ∧
      ∀ x ∈ C, Poly M.act N ⊤ x → x ∈ M.ρ.range := by
  obtain ⟨N,h,F,_,hS⟩ := R.cover hs hh R.top (.nil _)
  letI := R.normal h
  refine ⟨N,R.normal h,⟨F⟩,R.ring h F,
    R.range_le _ (fun g => (R.coeff h F).group (Subgroup.mem_top g)),hS,fun x hx hy => ?_⟩
  refine F.intersection (R.independent h) (R.base h) _ ?_ (fun g => ⟨regular G p g,rfl⟩) hx hy
  rintro _ ⟨z,rfl⟩
  exact ⟨push p N.subtype z,rfl⟩

end Refinement

end Parafree.Fractions

end

/-!
## Splitting a finite family of invariant integral characters into central cyclic factors
-/

noncomputable section

namespace Parafree.Fractions

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H J N K : Subgroup G} {x y : D}

namespace CyclicFlag

/-- Cut down by a central integer-valued character, including a redundant cut. -/
theorem cut (J : Subgroup G) [J.Normal] (c : G → ℤ)
    (hm : ∀ a ∈ J, ∀ b ∈ J, c (a*b) = c a + c b)
    (hc : ∀ s a, a ∈ J → c (s*a*s⁻¹) = c a) :
    ∃ H : Subgroup G, H.Normal ∧ Nonempty (CyclicFlag J H) ∧
      ∀ a, a ∈ H ↔ a ∈ J ∧ c a = 0 := by
  classical
  have one : c 1 = 0 := by
    have h := hm 1 J.one_mem 1 J.one_mem
    rw [one_mul] at h
    omega
  let χ : J →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (c g.val)
      map_one' := by change Multiplicative.ofAdd (c 1) = _;rw [one];rfl
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (hm _ a.property _ b.property) }
  have hk (a : J) : a ∈ χ.ker ↔ c a.val = 0 := by
    rw [MonoidHom.mem_ker,← Multiplicative.toAdd.injective.eq_iff]
    rfl
  by_cases hn : ∀ a, χ a = 1
  · exact ⟨J,inferInstance,⟨.nil _⟩,fun a =>
      ⟨fun h => ⟨h,(hk ⟨a,h⟩).mp (hn _)⟩,And.left⟩⟩
  let H := χ.ker.map J.subtype
  have hf (a : G) : a ∈ H ↔ a ∈ J ∧ c a = 0 := by
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.property,(hk _).mp hb⟩
    exact fun h => ⟨⟨a,h.1⟩,(hk _).mpr h.2,rfl⟩
  have normal : H.Normal := by
    constructor
    intro a ha s
    obtain ⟨ha,hc'⟩ := (hf _).mp ha
    exact (hf _).mpr ⟨Subgroup.Normal.conj_mem inferInstance _ ha _,(hc s _ ha).trans hc'⟩
  obtain ⟨φ,⟨t⟩,he⟩ := Coherence.normalize χ hn
  let d (a : G) := if ha : a ∈ J then (φ ⟨a,ha⟩).toAdd else 0
  have hd {a : G} (ha : a ∈ J) : d a = (φ ⟨a,ha⟩).toAdd := dif_pos ha
  have heq (a b : J) (e : c a = c b) : φ a = φ b := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,he,
      MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact congrArg Multiplicative.ofAdd e
  refine ⟨H,normal,⟨.step (H := H) ?_ (.nil H)⟩,hf⟩
  refine { le := fun _ h => ((hf _).mp h).1
           deg := d
           prod := ?_
           ker := ?_
           lower := normal
           upper := inferInstance
           lift := t.t.val
           mem := t.t.property
           value := (hd t.t.property).trans t.ht
           fixed := ?_ }
  · intro a ha b hb
    rw [hd (J.mul_mem ha hb),hd ha,hd hb]
    exact congrArg Multiplicative.toAdd (map_mul φ ⟨a,ha⟩ ⟨b,hb⟩)
  · intro a ha
    rw [hd ha,hf,and_iff_right ha,← hk ⟨a,ha⟩,← he,MonoidHom.mem_ker,
      ← Multiplicative.toAdd.injective.eq_iff]
    rfl
  intro s a ha
  rw [hd (Subgroup.Normal.conj_mem inferInstance _ ha s),hd ha]
  exact congrArg Multiplicative.toAdd (heq _ _ (hc _ _ ha))

theorem cuts {ι : Type*} (T : Finset ι) (J : Subgroup G) [J.Normal] (c : ι → G → ℤ)
    (hm : ∀ i ∈ T, ∀ a ∈ J, ∀ b ∈ J, c i (a*b) = c i a + c i b)
    (hc : ∀ i ∈ T, ∀ s a, a ∈ J → c i (s*a*s⁻¹) = c i a) :
    ∃ H : Subgroup G, H.Normal ∧ Nonempty (CyclicFlag J H) ∧
      ∀ a, a ∈ H ↔ a ∈ J ∧ ∀ i ∈ T, c i a = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨J,inferInstance,⟨.nil _⟩,fun a => by simp⟩
  | @insert i T _ ih =>
    obtain ⟨H,hH,⟨F⟩,he⟩ := ih
      (fun j hj => hm _ (Finset.mem_insert_of_mem hj))
      (fun j hj => hc _ (Finset.mem_insert_of_mem hj))
    letI := hH
    obtain ⟨K,hK,⟨U⟩,hk⟩ := cut H (c i)
      (fun a ha b hb => hm _ (Finset.mem_insert_self _ _) a (F.le ha) b (F.le hb))
      (fun s a ha => hc _ (Finset.mem_insert_self _ _) s a (F.le ha))
    refine ⟨K,hK,⟨U.append F⟩,fun a => ?_⟩
    rw [hk,he,Finset.forall_mem_insert]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

end CyclicFlag

end Parafree.Fractions

end

/-!
## Central cyclic refinements from finitely many Magnus coefficients
-/

noncomputable section

namespace Parafree.Pro

universe u

open Fractions Magnus

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H J N K : Subgroup G} {r n : ℕ}

namespace Flag

theorem finite_words (r k : ℕ) :
    {w : List (Fin r) | w.length = k}.Finite := by
  apply (Set.finite_range (fun f : Fin k → Fin r => List.ofFn f)).subset
  intro w hw
  change w.length = k at hw
  subst k
  exact ⟨w.get,List.ofFn_get _⟩

theorem degree_flag (f : G →* Stage (F r) n) (J : Subgroup G) [J.Normal]
    (k : ℕ) (hk : k ≤ n) :
    ∃ H : Subgroup G, H.Normal ∧ Nonempty (CyclicFlag J H) ∧
      ∀ a, a ∈ H ↔ a ∈ J ∧ f a ∈ lowerCentral (Stage (F r) n) k := by
  classical
  induction k with
  | zero =>
    exact ⟨J,inferInstance,⟨.nil _⟩,fun a =>
      ⟨fun h => ⟨h,Subgroup.mem_top _⟩,And.left⟩⟩
  | succ k ih =>
    obtain ⟨H,hH,⟨B⟩,he⟩ := ih (by omega)
    letI := hH
    let E := stageLevel r n
    let T := (finite_words r (k+1)).toFinset
    have mem (w) : w ∈ T ↔ w.length = k+1 := Set.Finite.mem_toFinset _
    let c (w : List (Fin r)) (a : G) := coeff (E.lift (f a)) w
    have deep {a : G} (ha : a ∈ H) : Deep (E.lift (f a)) (k+1) :=
      deep_of_mem ((E.mem_lift (by omega : k ≤ n) _).mpr ((he _).mp ha).2)
    have mul (w) (hw : w ∈ T) (a b : G)
        (h : a ∈ H ∨ b ∈ H) : c w (a*b) = c w a + c w b := by
      have hw' := (mem w).mp hw
      unfold c
      rw [map_mul,E.coeff_mul_lift (by omega : w.length ≤ n)]
      rcases h with ha|hb
      · exact coeff_mul_of_deep _ _ (deep ha) (deep_one _) _ (by omega)
      exact coeff_mul_of_deep _ _ (deep_one _) (deep hb) _ (by omega)
    have conj (w) (hw : w ∈ T) (s a : G) (ha : a ∈ H) : c w (s*a*s⁻¹) = c w a := by
      have eq := mul w hw (s*a*s⁻¹) s (.inl (hH.conj_mem _ ha _))
      rw [inv_mul_cancel_right,mul w hw s a (.inr ha),add_comm (c w s)] at eq
      exact add_right_cancel eq.symm
    obtain ⟨K,hK,⟨A⟩,hA⟩ := CyclicFlag.cuts T H c
      (fun w hw a ha b _ => mul w hw a b (.inl ha)) conj
    refine ⟨K,hK,⟨A.append B⟩,fun a => ?_⟩
    rw [hA,← E.mem_lift hk,mem_lower_iff]
    constructor
    · rintro ⟨ha,hc⟩
      refine ⟨B.le ha,fun w hw => ?_⟩
      by_cases hw' : w.length = k + 1
      · exact hc w ((mem w).mpr hw')
      exact deep ha w (by omega)
    rintro ⟨ha,h⟩
    refine ⟨(he a).mpr ⟨ha,?_⟩,fun w hw => h w (by have := (mem w).mp hw;omega)⟩
    exact (E.mem_lift (by omega : k ≤ n) _).mp
      (mem_lower_iff.mpr (h.mono (by omega)))

theorem stage_flag (f : G →* Stage (F r) n) (J : Subgroup G) [J.Normal] :
    Nonempty (CyclicFlag J (J ⊓ f.ker)) := by
  obtain ⟨H,_,hF,he⟩ := degree_flag f J n le_rfl
  have hu : H = J ⊓ f.ker := by
    ext a
    rw [he,nil_stage,Subgroup.mem_bot,Subgroup.mem_inf,MonoidHom.mem_ker]
  rwa [← hu]

end Flag

end Parafree.Pro

end

/-!
## Finite support separation by flags for an arbitrary subgroup of a free completion
-/

noncomputable section

namespace Parafree.Pro

universe u

open Fractions Magnus

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H J N K : Subgroup G} {r n : ℕ}

namespace Flag

theorem closed_stage (hp : p.Prime) {f : P α →* Stage (F r) n} (hf : FiniteLevel f)
    (e : G →* P α) : ClosedAt p e (f.comp e).ker := by
  intro x hx
  obtain ⟨B,hB,hf',ht,q,hq⟩ :=
    stage_residual hp r n (f (e x)) (mt MonoidHom.mem_ker.mpr hx)
  let t : B ≃* ULift.{u} B := MulEquiv.ulift.symm
  let a := t.toMonoidHom.comp q
  exact ⟨_,(small_test (ht.of_equiv t) (hf.comp a) e).openAt,
    fun y hy => MonoidHom.mem_ker.mpr
      (show a ((f.comp e) y) = 1 by rw [MonoidHom.mem_ker.mp hy,map_one]),
    fun h => hq (t.injective ((MonoidHom.mem_ker.mp h).trans (map_one t).symm))⟩

theorem closed_inf (h : ClosedAt p e J) (h' : ClosedAt p e H) :
    ClosedAt p e (J ⊓ H) := by
  intro x hx
  by_cases hm : x ∈ J
  · obtain ⟨U,hu,h₁,h₂⟩ := h' _ (fun hk => hx ⟨hm,hk⟩)
    exact ⟨U,hu,inf_le_right.trans h₁,h₂⟩
  obtain ⟨U,hu,h₁,h₂⟩ := h _ hm
  exact ⟨U,hu,inf_le_left.trans h₁,h₂⟩

theorem omit_one (hp : p.Prime) (he : Function.Injective e)
    (J : Subgroup G) [J.Normal] (hJ : ClosedAt p e J) {x : G} (hx : x ≠ 1) :
    ∃ H : Subgroup G, H.Normal ∧ ClosedAt p e H ∧ Nonempty (CyclicFlag J H) ∧ x ∉ H := by
  obtain ⟨n,hn⟩ := separate (show e x ≠ 1 from fun h => hx (he (h.trans (map_one e).symm)))
  obtain ⟨r,g,hg⟩ := finite_coordinate hn
  let f := (proj _ n).comp (induced g)
  have hf : FiniteLevel f := (FiniteLevel.induced (f := proj _ n) ⟨n,le_rfl⟩ g)
  exact ⟨J ⊓ (f.comp e).ker,inferInstance,closed_inf hJ (closed_stage hp hf e),
    stage_flag _ _,fun h => hg (MonoidHom.mem_ker.mp h.2)⟩

theorem avoid (hp : p.Prime) (he : Function.Injective e)
    (J : Subgroup G) [J.Normal] (hJ : ClosedAt p e J) {S : Set G} (hS : S.Finite) :
    ∃ H : Subgroup G, H.Normal ∧ ClosedAt p e H ∧ Nonempty (CyclicFlag J H) ∧
      ∀ a ∈ S, a ∈ H → a = 1 := by
  classical
  induction S,hS using Set.Finite.induction_on with
  | empty => exact ⟨J,inferInstance,hJ,⟨.nil _⟩,by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨H,hH,hc,⟨B⟩,ha⟩ := ih
    letI := hH
    by_cases hn : x = 1
    · refine ⟨H,hH,hc,⟨B⟩,fun a h h' => ?_⟩
      rcases Set.mem_insert_iff.mp h with rfl|h
      · exact hn
      exact ha _ h h'
    obtain ⟨K,hK,hd,⟨F⟩,hn'⟩ := omit_one hp he H hc hn
    refine ⟨K,hK,hd,⟨F.append B⟩,fun a h h' => ?_⟩
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact (hn' h').elim
    exact ha _ h (F.le h')

end Flag

def Compatible.refinement (h : Compatible e M) : Refinement M where
  prime := h.prime
  admissible N := N.Normal ∧ ClosedAt p e N
  normal := fun a => a.1
  independent := fun a => independent_closed h.ind a.2
  top := ⟨inferInstance,(open_top _ _).closed⟩
  separate := by
    intro J hJ S hS
    letI := hJ.1
    let d (m : G × G) := m.1 * m.2⁻¹
    obtain ⟨N,hN,hc,hF,ha⟩ := Flag.avoid h.prime h.injective J hJ.2 ((hS.prod hS).image d)
    exact ⟨N,⟨hN,hc⟩,hF,fun a ha' b hb hab =>
      mul_inv_eq_one.mp (ha _ ⟨(a,b),⟨ha',hb⟩,rfl⟩ hab)⟩

end Parafree.Pro

end
