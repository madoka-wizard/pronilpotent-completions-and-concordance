module

public import Parafree.SeparatedCover
public import Parafree.ProCovers
public import Parafree.CosetBasis
public import Parafree.WeightedRow
public import Parafree.HeightRange
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Parafree.TwinCover
public import Parafree.GroupRingConclusion
public import Parafree.HmlDescent
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Nontrivial return domains and their annihilators in a free factor
-/

noncomputable section

namespace Parafree.Coherence

universe u

open Factor Dehn.Extension

variable {G : Type u} [Group G] {U V J : Subgroup G} {S : Set G}
    {α : G ≃* G} {g j x : G} {n m : ℕ}

/-- A free factor is malnormal. Use the vanishing part of the
intersection extension, with the ambient homomorphism equal to id. -/
theorem factor_malnormal (h : Generates U V S) (he : Extends U V S)
    (hg : g ∈ V) (hx : x ∈ U) (hne : x ≠ 1) (hm : g*x*g⁻¹ ∈ U) : g ∈ U := by
  obtain ⟨k,_,hk,hk'⟩ := extend_intersection h he h.le
    (show Law (U ⊓ U) (id : G → G) from fun _ _ _ _ => rfl)
  have hc : Mark (J := U) U (g⁻¹ • start U) := by
    by_contra ht
    have hu := hk' g hg ht x hx hm
    rw [hk _ ⟨hm,hm⟩,id_eq] at hu
    exact hne (mul_left_cancel ((mul_inv_eq_one.mp hu).trans (mul_one _).symm))
  obtain ⟨a,ha,ha'⟩ := hc
  change _ = QuotientGroup.mk (g⁻¹*1) at ha'
  rw [mul_one] at ha'
  have hu := U.mul_mem ha (QuotientGroup.eq.mp ha')
  rw [mul_inv_cancel_left] at hu
  exact U.inv_mem_iff.mp hu

theorem ann_conjugate {A B : Subgroup G} {b : G} (hb : b ∈ U)
    (h : ∀ x ∈ A, b*x*b⁻¹ ∈ B) : ann U B ⊆ ann U A := by
  intro χ hχ x hx
  let y : U := ⟨b,hb⟩
  have he := hχ (y*x*y⁻¹) (h x.val hx)
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

theorem Banded.transport (h : Banded α U)
    (hg : g ∈ band α U n) (hj : j ∈ band α U n)
    (hn : returnGroup α U n g ≠ ⊥) {a : G} (ha : a ∈ U)
    (he : ∀ x ∈ returnGroup α U n g, a*x*a⁻¹ ∈ returnGroup α U n j) :
    ∀ x ∈ returnGroup α U n j, a⁻¹*x*(a⁻¹)⁻¹ ∈ returnGroup α U n g := by
  obtain ⟨S,_,hs,hs',_⟩ := h n
  let c := j * (α^n) a * g⁻¹
  have hc : c ∈ band α U n :=
    (band α U n).mul_mem ((band α U n).mul_mem hj (pow_in_band ha _ _))
      ((band α U n).inv_mem hg)
  have hu : c ∈ U := by
    obtain ⟨z,hz,hz'⟩ := some_nontrivial hn
    have hne : via α n g z ≠ 1 :=
      fun hh => hz' ((via α n g).injective (hh.trans (map_one _).symm))
    apply factor_malnormal hs hs' hc (show via α n g z ∈ U from hz.2) hne
    change c * (g * (α^n) z * g⁻¹) * c⁻¹ ∈ U
    have hr := (in_return.mp (he z hz)).2
    simpa only [c,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,
      inv_mul_cancel_left,inv_mul_cancel,mul_one] using hr
  intro x hx
  obtain ⟨hx,hx'⟩ := in_return.mp hx
  refine in_return.mpr ⟨U.mul_mem (U.mul_mem (U.inv_mem ha) hx) (U.inv_mem (U.inv_mem ha)),?_⟩
  have hr := U.mul_mem (U.mul_mem (U.inv_mem hu) hx') hu
  simpa only [c,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,
    inv_mul_cancel_left,inv_mul_cancel,mul_one] using hr

/-- Two occurrences of the same annihilator, not necessarily at the
same level, have conjugate domains. -/
theorem Banded.same_domain (h : Banded α U) (hr : ResiduallyP G 2)
    (hg : g ∈ band α U n) (hj : j ∈ band α U m) (hlen : n ≤ m)
    (hn : returnGroup α U n g ≠ ⊥) (hn' : returnGroup α U m j ≠ ⊥)
    (he : ann U (returnGroup α U n g) = ann U (returnGroup α U m j)) :
    ∃ a ∈ U, (∀ x ∈ returnGroup α U n g, a*x*a⁻¹ ∈ returnGroup α U m j) ∧
      ∀ x ∈ returnGroup α U m j, a⁻¹*x*(a⁻¹)⁻¹ ∈ returnGroup α U n g := by
  obtain ⟨z,hz,hz'⟩ := h.refine_le hj hn' hlen
  obtain ⟨a,ha,ht⟩ := h.related hr hg hz hn ((ann_anti hz').trans he.ge)
  have hu := h.transport hg hz hn ha ht
  have hq : returnGroup α U m j = returnGroup α U n z := by
    by_contra hn
    have hs := ann_strict hr (h.retracts hj) (h.retracts hz) (lt_of_le_of_ne hz' hn)
    exact hs.2 (he.ge.trans (ann_conjugate (U.inv_mem ha) hu))
  rw [hq]
  exact ⟨a,ha,ht,hu⟩

end Parafree.Coherence

end

/-!
## Transporting a long return to a positive translate of its domain
-/

noncomputable section

namespace Parafree.Coherence

universe u

open Factor Dehn.Extension

variable {G : Type u} [Group G] {U V J : Subgroup G} {S : Set G}
    {α : G ≃* G} {g j x : G} {n m : ℕ}

/-- For large levels every type appearing has also appeared at some
bounded level and occurs again at arbitrarily large levels. -/
theorem finite_types {I : Type u} [Finite I] (R : I → ℕ → Prop) :
    ∃ k : ℕ, ∀ i n, k ≤ n → R i n → (∃ j ≤ k, R i j) ∧ (∀ t, ∃ l ≥ t, R i l) := by
  have he (i : I) : ∃ k : ℕ, ∀ n ≥ k, R i n →
      (∃ j ≤ k, R i j) ∧ (∀ t, ∃ l ≥ t, R i l) := by
    by_cases h : ∀ t, ∃ l ≥ t, R i l
    · obtain ⟨j,_,hj⟩ := h 0
      exact ⟨j,fun _ _ _ => ⟨⟨j,le_rfl,hj⟩,h⟩⟩
    push Not at h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,fun n hn hh => (hk n hn hh).elim⟩
  choose v hv using he
  obtain ⟨k,hk⟩ := (Set.finite_range v).bddAbove
  refine ⟨k,?_⟩
  intro i n hn hi
  have hki : v i ≤ k := hk ⟨i,rfl⟩
  obtain ⟨⟨j,hj,hj'⟩,hh⟩ := hv i n (hki.trans hn) hi
  exact ⟨⟨j,hj.trans hki,hj'⟩,hh⟩

def Occurs (α : G ≃* G) (U : Subgroup G) (A : Set (U →* Cp 2)) (n : ℕ) : Prop :=
  ∃ g ∈ band α U n, returnGroup α U n g ≠ ⊥ ∧ ann U (returnGroup α U n g) = A

/-- A nontrivial subgroup that returns at depth m+1 first returns
at depth one, then the image returns at depth m. -/
theorem Banded.shift_domain (h : Banded α U)
    (hs : Generates (band α U m) (band α U (m+1)) S)
    (ht : Extends (band α U m) (band α U (m+1)) S)
    (hg : g ∈ band α U (m+1)) (hJ : J ≠ ⊥) (hl : J ≤ returnGroup α U (m+1) g) :
    ∃ b ∈ band α U m, returnGroup α U m b ≠ ⊥ ∧
      ∃ c : G, ∀ x ∈ J, c * α x * c⁻¹ ∈ returnGroup α U m b := by
  obtain ⟨a,ha,ha'⟩ := h.refine_le hg (fun he => hJ (bot_unique (hl.trans he.le))) (by omega : 1 ≤ m+1)
  let b := g * ((α^m) a)⁻¹
  have hb : b ∈ band α U (m+1) := by
    have hu := pow_band ha m
    rw [Nat.add_comm] at hu
    exact (band α U (m+1)).mul_mem hg ((band α U (m+1)).inv_mem hu)
  have he (x : G) (hx : x ∈ J) : a * α x * a⁻¹ ∈ returnGroup α U m b := by
    have hw := (in_return.mp (ha' (hl hx))).2
    rw [pow_one] at hw
    refine in_return.mpr ⟨hw,?_⟩
    have hm := (in_return.mp (hl hx)).2
    rw [pow_succ,MulAut.mul_apply] at hm
    simpa only [b,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,
      inv_mul_cancel,mul_one] using hm
  obtain ⟨x,hx,hx'⟩ := some_nontrivial hJ
  have hn : via α 1 a x ≠ 1 :=
    fun h => hx' ((via α 1 a).injective (h.trans (map_one _).symm))
  have hy : via α 1 a x ∈ returnGroup α U m b := by
    change a * (α ^ 1) x * a⁻¹ ∈ _
    rw [pow_one]
    exact he x hx
  have hc : (α^m) (via α 1 a x) ≠ 1 :=
    fun e => hn ((α^m).injective (e.trans (map_one _).symm))
  have hm := in_return.mp hy
  exact ⟨b,factor_malnormal hs ht hb (pow_in_band hm.1 α m) hc (band_initial hm.2),
    fun e => hn (Subgroup.mem_bot.mp (e ▸ hy)),a,he⟩

/-- A finite family of nontrivial recurrent domains, each mapped
into another by a conjugated positive translate, contains a cycle. -/
theorem finite_cycle {I : Type u} [Finite I] [Nonempty I]
    (R : I → Subgroup G) (ht : ∀ i, ∃ j, ∃ a : G, ∀ x ∈ R i, a*α x*a⁻¹ ∈ R j) :
    ∃ i m, 0 < m ∧ ∃ a : G, ∀ x ∈ R i, a*(α^m) x*a⁻¹ ∈ R i := by
  choose f a ha using ht
  have hp (i : I) (m : ℕ) : ∃ b : G, ∀ x ∈ R i, b*(α^m) x*b⁻¹ ∈ R (f^[m] i) := by
    induction m with
    | zero => exact ⟨1,fun x hx => by simpa using hx⟩
    | succ m ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨a (f^[m] i) * α b,?_⟩
      intro x hx
      rw [Function.iterate_succ_apply',pow_succ',MulAut.mul_apply]
      simpa only [map_mul,map_inv,mul_inv_rev,mul_assoc] using ha _ _ (hb x hx)
  let y := Classical.arbitrary I
  have hc : ¬ Function.Injective (fun n : ℕ => f^[n] y) :=
    fun h => @not_finite ℕ _ (Finite.of_injective _ h)
  obtain ⟨k,l,he,hne⟩ := Function.not_injective_iff.mp hc
  change f^[k] y = f^[l] y at he
  have hw (k l : ℕ) (he : f^[k] y = f^[l] y) (hlt : k < l) :
      ∃ i m, 0 < m ∧ ∃ a : G, ∀ x ∈ R i, a*(α^m) x*a⁻¹ ∈ R i := by
    have hv := hp (f^[k] y) (l-k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le,← he] at hv
    exact ⟨_,l-k,by omega,hv⟩
  exact (lt_or_gt_of_ne hne).elim (hw k l he) (hw l k he.symm)

end Parafree.Coherence

end

/-!
## An ascending finitely generated subgroup from unbounded returns
-/

noncomputable section

namespace Parafree.Coherence

universe u

open Factor Dehn.Extension

variable {G : Type u} [Group G] {U V J : Subgroup G} {S : Set G}
    {α : G ≃* G} {g j x : G} {n m : ℕ}

/-- The obstruction to a separated translate, without an assumption
about heights of individual conjugacy classes. -/
def Ascending (α : G ≃* G) : Prop :=
  ∃ J : Subgroup G, J.FG ∧ J ≠ ⊥ ∧
    ∃ m : ℕ, 0 < m ∧ ∃ c : G, ∀ x ∈ J, c*(α^m) x*c⁻¹ ∈ J

theorem Banded.cycle (h : Banded α U) (hu : U.FG) (hr : ResiduallyP G 2)
    (hs : ∀ m, ∃ S : Set G, Generates (band α U m) (band α U (m+1)) S ∧
      Extends (band α U m) (band α U (m+1)) S)
    (ha : ∀ m > 0, ∃ g ∈ band α U m, returnGroup α U m g ≠ ⊥) : Ascending α := by
  let _ := (Group.fg_iff_subgroup_fg U).mpr hu
  let _ : Finite (U →* Cp 2) := finite_hom_of_fg
  obtain ⟨k,hk⟩ := finite_types (Occurs α U)
  let I := {A : Set (U →* Cp 2) // ∃ m ≥ k, Occurs α U A m}
  have hi : Nonempty I := by
    obtain ⟨g,hg,hg'⟩ := ha (k+1) (by omega)
    exact ⟨⟨_,k+1,by omega,g,hg,hg',rfl⟩⟩
  have hex (i : I) : (∃ j ≤ k, Occurs α U i.val j) ∧ (∀ t, ∃ l ≥ t, Occurs α U i.val l) := by
    obtain ⟨m,hm,hm'⟩ := i.property
    exact hk _ m hm hm'
  have rep (i : I) : ∃ n ≤ k, ∃ g ∈ band α U n, returnGroup α U n g ≠ ⊥ ∧
      ann U (returnGroup α U n g) = i.val := (hex i).1
  choose n hn v hv hne hann using rep
  let R (i : I) := returnGroup α U (n i) (v i)
  have he (i : I) : ∃ j, ∃ c : G, ∀ x ∈ R i, c * α x * c⁻¹ ∈ R j := by
    obtain ⟨m,hm,g,hg,hg',he⟩ := (hex i).2 (k+1)
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨a,ha,hl,_⟩ := h.same_domain hr (hv i) hg ((hn i).trans (by omega)) (hne i)
        hg' ((hann i).trans he.symm)
      let w := g * (α^(m+1)) a
      have hw : w ∈ band α U (m+1) := (band α U _).mul_mem hg (pow_in_band ha _ _)
      have hr' : R i ≤ returnGroup α U (m+1) w := by
        intro x hx
        have hp := (in_return.mp (hl x hx)).2
        apply in_return.mpr
        refine ⟨hx.1,?_⟩
        simpa only [w,map_mul,map_inv,mul_inv_rev,mul_assoc] using hp
      obtain ⟨S,hS,hS'⟩ := hs m
      obtain ⟨b,hb,hb',c,hc⟩ := h.shift_domain hS hS' hw (hne i) hr'
      let j : I := ⟨ann U (returnGroup α U m b),m,by omega,b,hb,hb',rfl⟩
      obtain ⟨d,_,_,hd⟩ := h.same_domain hr (hv j) hb ((hn j).trans (by omega)) (hne j)
        hb' (hann j)
      refine ⟨j,d⁻¹*c,fun x hx => ?_⟩
      simpa only [R,mul_inv_rev,inv_inv,mul_assoc] using hd _ (hc x hx)
  obtain ⟨i,m,hm,hc⟩ := finite_cycle R he
  exact ⟨R i,(h.retracts (hv i)).fg hu,hne i,m,hm,hc⟩

theorem separated_of_no_ascending [IsFreeGroup G] (hr : ResiduallyP G 2)
    (h : ¬Ascending α) {D₀ : Subgroup G} {Y : Finset G}
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α U) Y)
    (hm : Optimum α D₀ Y.card) :
    ∃ m > 0, ∀ g ∈ band α U m, ∀ x ∈ U, g * (α^m) x * g⁻¹ ∈ U → x = 1 := by
  by_contra! hne
  have hb : Banded α U := band_basis hr hu hd hy hm
  apply h
  apply hb.cycle hu hr (fun m => ⟨_,pow_generates hy m,pow_extends hr hu hd hy hm m⟩)
  intro m hm
  obtain ⟨g,hg,x,hx,hx',hne⟩ := hne m hm
  exact ⟨g,hg,fun he => hne (Subgroup.mem_bot.mp (he ▸ in_return.mpr ⟨hx,hx'⟩))⟩

end Parafree.Coherence

end

/-!
## A finitely generated subgroup cannot contain an infinite drift of a detected element
-/

noncomputable section

namespace Parafree.Coherence

universe u v

open Fractions

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
    {σ : G →* D} {χ : G →* Multiplicative ℤ} {t : G}

/-- With coefficients in the division closure of a fixed subgroup, the
image of a finitely generated subgroup under a crossed homomorphism
is contained in a finite span. -/
theorem finite_cross_span {J : Subgroup χ.ker} (hj : J.FG)
    {d : G → D} (hd : Cross σ d) :
    ∃ S : Set D, S.Finite ∧ ∀ x ∈ J, d x.val ∈ Submodule.span (hull σ χ.ker) S := by
  obtain ⟨F,hF⟩ := hj
  let S := (fun x : χ.ker => d x.val) '' (F : Set χ.ker)
  let V := Submodule.span (hull σ χ.ker) S
  have sm (x : χ.ker) {z : D} (hz : z ∈ V) : σ x.val * z ∈ V :=
    V.smul_mem (⟨σ x.val,in_hull x.property⟩ : hull σ χ.ker) hz
  have ho : d 1 = 0 := by
    have hh := hd 1 1
    rw [one_mul,map_one,one_mul] at hh
    exact (add_right_cancel ((zero_add (d 1)).trans hh)).symm
  refine ⟨S,F.finite_toSet.image _,?_⟩
  rw [← hF]
  intro x hx
  change d x.val ∈ V
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | one => exact ho.symm ▸ V.zero_mem
  | mul x y _ _ hx hy =>
    change d (x.val*y.val) ∈ V
    rw [hd]
    exact V.add_mem hx (sm x hy)
  | inv x _ hx =>
    have e := hd x.val⁻¹ x.val
    rw [inv_mul_cancel,ho] at e
    change d x.val⁻¹ ∈ V
    rw [add_eq_zero_iff_eq_neg.mp e.symm]
    exact V.neg_mem (sm x⁻¹ hx)

theorem power_independent (hi : Independent σ χ.ker) (ht : χ t ≠ 1) :
    LinearIndependent (hull σ χ.ker) (fun i : ℕ => σ (t^i)) := by
  apply independent_family hi (t := fun i : ℕ => t^i)
  intro i j h
  have e := MonoidHom.mem_ker.mp h
  rw [map_mul,map_inv,mul_inv_eq_one] at e
  have hh := congrArg Multiplicative.toAdd e
  simp only [map_pow,toAdd_pow,nsmul_eq_mul] at hh
  have hn : (χ t).toAdd ≠ 0 := fun h => ht (Multiplicative.toAdd.injective h)
  exact Int.ofNat_injective (mul_right_cancel₀ hn hh)

/-- Subtract the inner part and scale on the right, so that the
conjugates of b give exactly the powers of σ(t). -/
theorem normalize_cross (hi : Independent σ χ.ker) (ht : χ t ≠ 1)
    {b : G} (h : Detects σ t b) :
    ∃ d : G → D, Cross σ d ∧ d t = 0 ∧ d b = 1 := by
  have hz : σ t - 1 ≠ 0 := by
    intro he
    have ho : Outside σ χ.ker (1 * σ t) :=
      Exterior.term (one_mem _) (fun hm => ht (MonoidHom.mem_ker.mp hm))
    rw [one_mul,sub_eq_zero.mp he] at ho
    exact one_ne_zero (hi _ (one_mem _) ho)
  obtain ⟨f,hf,he⟩ := h
  let c := removeInner σ f t
  have hc : Cross σ c := hf.remove t
  have hct : c t = 0 := by
    unfold c
    rw [removeInner,mul_inv_cancel_left₀ hz,sub_self]
  have hcb : c b ≠ 0 := fun e => he ((sub_eq_zero.mp e).trans (mul_assoc _ _ _).symm)
  refine ⟨fun g => c g * (c b)⁻¹,?_,by simp only [hct,zero_mul],mul_inv_cancel₀ hcb⟩
  intro x y
  dsimp only
  rw [hc,add_mul,mul_assoc]

theorem no_drift (hi : Independent σ χ.ker) (ht : χ t ≠ 1)
    {J : Subgroup χ.ker} (hj : J.FG) {b : χ.ker} (hb : b ∈ J)
    (h : Detects σ t b.val)
    (ha : ∀ x ∈ J, ∃ y ∈ J, y.val = t*x.val*t⁻¹) : False := by
  obtain ⟨d,hd,hdt,hdb⟩ := normalize_cross hi ht h
  obtain ⟨S,hS,he⟩ := finite_cross_span hj hd
  have ret (n : ℕ) : ∃ x ∈ J, d x.val = σ (t^n) := by
    induction n with
    | zero => exact ⟨b,hb,by rw [hdb,pow_zero,map_one]⟩
    | succ n ih =>
      obtain ⟨x,hx,hx'⟩ := ih
      obtain ⟨y,hy,hy'⟩ := ha x hx
      refine ⟨y,hy,?_⟩
      have hh := congrArg d (show y.val * t = t * x.val by rw [hy',inv_mul_cancel_right])
      rw [hd,hd,hdt,mul_zero,add_zero,zero_add,hx',← map_mul,← pow_succ'] at hh
      exact hh
  let _ := hS.to_subtype
  refine @not_finite ℕ _ ?_
  apply LinearIndependent.finite_of_le_span_finite _ (power_independent hi ht) S
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx,hx'⟩ := ret i
  change σ (t^i) ∈ Submodule.span (hull σ χ.ker) S
  rw [← hx']
  exact he x hx

end Parafree.Coherence

end

/-!
## Separated free factors in the local covers of the completion
-/

noncomputable section

namespace Parafree.Coherence

universe u v

open Fractions

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
    {σ : G →* D} {χ : G →* Multiplicative ℤ} {t : G}

theorem no_ascending (s : Splitting χ) (hc : CyclicCentralizers G)
    (hi : Independent σ χ.ker) (h : ∀ x y, ¬ Commute x y → Detects σ x y) :
    ¬Ascending (action s) := by
  rintro ⟨J,hj,hj',m,hm,c,ha⟩
  let t := c.val * s.t^m
  have ht : χ t ≠ 1 := by
    intro e
    have hh := congrArg Multiplicative.toAdd e
    rw [show t = c.val * s.t^m from rfl,map_mul,MonoidHom.mem_ker.mp c.property,
      one_mul,s.height_power,toAdd_one] at hh
    omega
  obtain ⟨b,hb,hb'⟩ := Factor.some_nontrivial hj'
  have hn := Height.no_commute hc (b := b.val) (fun e => hb' (Subtype.ext e))
    (MonoidHom.mem_ker.mp b.property) ht
  apply no_drift hi ht hj hb (h t b.val (fun he => hn he.symm))
  intro x hx
  refine ⟨_,ha x hx,?_⟩
  change c.val * ((action s ^ m) x).val * c.val⁻¹ = t * x.val * t⁻¹
  rw [action_pow]
  simp only [t,mul_inv_rev,mul_assoc]

theorem twin_of_no_ascending [Group.FG G] [IsFreeGroup χ.ker] (s : Splitting χ)
    (hr : ResiduallyP G 2) (he : ¬Ascending (action s)) : HasTwinCover G := by
  have hr' := Almost.on_subgroup hr χ.ker.subtype_injective
  obtain ⟨D₀,hD,hseed⟩ := seed_fg s
  obtain ⟨U,Y,Z,hu,hd,hy,hm,hz,hn⟩ := symmetric_optimum (action s) hD hseed
  obtain ⟨m,hpos,hsep⟩ := separated_of_no_ascending hr' he hu hd hy hm
  refine ⟨cyclicCover χ m,Subgroup.finiteIndex_iff.mpr ?_,
    power_twin hr' hu hd hy hm hz hn hpos (hseed.mono hd) hsep⟩
  rw [cyclicCover_index χ s.surjective]
  exact hpos.ne'

end Parafree.Coherence

namespace Parafree.Pro

universe u

open Fractions Coherence

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ}

theorem Compatible.no_ascending (h : Compatible e M) (S : System T M) (W : Weight T m)
    (s : Splitting W.char) : ¬Ascending (action s) := by
  let u := (T.H m).subtype
  have hu := (T.H m).subtype_injective
  have hr := h.restrict u hu
  apply Coherence.no_ascending s (cyclic_sub hr.injective) _ hr.sep
  rw [restrict_act]
  have hk : W.char.ker = W.kernel.comap u := by
    ext x
    change W.char x = 1 ↔ x.val ∈ T.H m ∧ W.val x.val = 0
    exact ⟨fun he => ⟨x.property,congrArg Multiplicative.toAdd he⟩,
      fun he => Multiplicative.toAdd.injective he.2⟩
  rw [hk]
  exact independent_comap u (S.ind W.le_kernel)

/-- A finite extension of a finite extension of a separated symmetric HNN group. -/
theorem symmetric_cover [Group.FG G] [Nontrivial G] (he : Function.Injective e) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ HasTwinCover H := by
  obtain ⟨M,hM⟩ := finite_model he Nat.prime_two
  obtain ⟨T,hs,ht⟩ := hM.system
  obtain ⟨A⟩ := hM.family
  obtain ⟨m,L,⟨R⟩⟩ := prepare hs A
  obtain ⟨a,ha⟩ := (ht m).pindex Nat.prime_two
  let _ : (T.H m).FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a Nat.prime_two.ne_zero)
  let _ := kernel_free he R
  let s := Splitting.choose (L.W.surjective L.onto)
  exact ⟨T.H m,inferInstance,twin_of_no_ascending s
    (Almost.on_subgroup (residual_sub he 2 Nat.prime_two) (T.H m).subtype_injective)
    (hM.no_ascending hs L.W s)⟩

end Parafree.Pro

end

/-!
## Hyperbolicity and compact special covers for finitely generated subgroups
-/

noncomputable section

namespace Parafree.Pro

universe u

open CategoryTheory Coherence

variable {α G : Type u} [Group G] {e : G →* P α}

/-- The subgroup need not itself have free nilpotent quotients. -/
theorem hyperbolic_special [Group.FG G] (he : Function.Injective e) :
    WordHyperbolic G ∧ VirtuallyCompactSpecial G := by
  rcases subsingleton_or_nontrivial G with hz|hh
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hz.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact ⟨wordHyperbolic_free G,(consequenceE_free G).1⟩
  obtain ⟨H,_,J,_,⟨T⟩⟩ := symmetric_cover he
  exact ⟨(T.P.hyperbolic.of_finiteIndex (H := J)).of_finiteIndex (H := H),
    (T.special.of_finiteIndex (L := J)).of_finiteIndex (L := H)⟩

theorem locally_hyperbolic (he : Function.Injective e) : LocallyHyperbolic G := by
  intro H hh
  let _ := (Group.fg_iff_subgroup_fg _).mpr hh
  exact (hyperbolic_special (e := e.comp H.subtype) (he.comp H.subtype_injective)).1

/-- The cover and the finite-presentation, dimension and linearity assertions of B.
Here the finite special complex is for a subgroup of finite index. -/
theorem subgroup_geometry (H : Subgroup (P α)) (hh : H.FG) :
    (Nontrivial H → ∀ p : ℕ, p.Prime → HasFreeKernelCover H p) ∧
    HasThinTriangles H ∧ LocallyHyperbolic H ∧ VirtuallyCompactSpecial H ∧
    (∃ J : Subgroup H, J.FiniteIndex ∧ HasFiniteSpecialComplex J) ∧
    Group.IsFinitelyPresented H ∧
    HasProjectiveDimensionLT (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)) 3 ∧
    (∃ N : ℕ, 0 < N ∧ ∃ f : H →* Matrix.GeneralLinearGroup (Fin N) ℤ, Function.Injective f) := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr hh
  obtain ⟨h,s⟩ := hyperbolic_special H.subtype_injective
  exact ⟨fun _ _ hp => local_cover H.subtype_injective hp,h.thin_triangles,
    locally_hyperbolic H.subtype_injective,s,s.finite_complex,finitely_presented H hh,
    Homology.local_pd _ H.subtype_injective,s.integrallyLinear.positive⟩

end Parafree.Pro

end

/-!
## Malnormality of finite intervals in the full free kernel
-/

noncomputable section

namespace Parafree.Coherence

universe u

open Factor Dehn.Extension

variable {G : Type u} [Group G] {U V J : Subgroup G} {S : Set G}
    {α : G ≃* G} {g j x : G} {n m : ℕ}

variable {D₀ : Subgroup G} {Y Z : Finset G}

theorem backward_generators (hz : Generates U (step α.symm U) Z) :
    Generates (band α U n) (step α.symm (band α U n)) Z := by
  refine ⟨le_step,fun _ hx => step_mono band_initial (hz.mem hx),?_⟩
  intro H hh ht
  have he := hz.least (band_initial.trans hh) ht
  apply step_le hh
  have hn : band α.symm.symm U n ≤ H := by simpa using hh
  exact band_back hn (fun _ hx => he (step_in _ hx))

theorem band_initial_mono (α : G ≃* G) (h : U ≤ V) (n : ℕ) :
    band α U n ≤ band α V n := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_mono ih

variable [IsFreeGroup G]

/-- Every finite positive interval is a free factor in every larger
interval with preassigned nonnegative and nonpositive endpoints. -/
theorem interval_extends (hr : ResiduallyP G 2) (hu : U.FG) (hd : D₀ ≤ U)
    (hy : Generates U (step α U) Y) (hm : Optimum α D₀ Y.card)
    (hz : Generates U (step α.symm U) Z) (hn : Optimum α.symm D₀ Z.card)
    (n a b : ℕ) :
    ∃ S : Set G, Generates (band α U n) (band α.symm (band α (band α U n) a) b) S ∧
      Extends (band α U n) (band α.symm (band α (band α U n) a) b) S := by
  obtain ⟨B,hB,hB'⟩ := shifted_set hy n
  have hd' : D₀ ≤ band α U n := hd.trans band_initial
  obtain ⟨S,_,hS,hS',_⟩ := band_basis hr (band_fg hu _ _) hd' hB' (hB.symm ▸ hm) a
  have hz' : Generates (band α (band α U n) a)
      (step α.symm (band α (band α U n) a)) Z := backward_generators (backward_generators hz)
  obtain ⟨T,_,hT,hT',_⟩ := band_basis hr (band_fg (band_fg hu _ _) _ _)
    (hd'.trans band_initial) hz' hn b
  exact ⟨S ∪ T,hS.compose hT,hS'.compose hT' hS.le hS.mem⟩

theorem interval_malnormal (hr : ResiduallyP G 2) (hu : U.FG) (hd : D₀ ≤ U)
    (hy : Generates U (step α U) Y) (hm : Optimum α D₀ Y.card)
    (hz : Generates U (step α.symm U) Z) (hn : Optimum α.symm D₀ Z.card)
    (hs : ∀ L : Subgroup G, (∀ b ∈ D₀, ∀ n : ℤ, (α ^ n) b ∈ L) → L = ⊤)
    (hx : x ∈ band α U n) (hne : x ≠ 1) (hg : g*x*g⁻¹ ∈ band α U n) :
    g ∈ band α U n := by
  obtain ⟨a,ha⟩ := twoBand_covers hd hd hs g
  obtain ⟨S,hS,hS'⟩ := interval_extends hr hu hd hy hm hz hn n a a
  refine factor_malnormal hS hS' ?_ hx hne hg
  have he : twoBand α U U a ≤ band α.symm (band α (band α U n) a) a :=
    sup_le ((band_initial_mono α band_initial a).trans band_initial)
      (band_initial_mono _ (band_initial.trans band_initial) a)
  exact he ha

/-- All sufficiently distant translates are separated, including
conjugation by arbitrary elements of the kernel. -/
theorem eventual_separation (hr : ResiduallyP G 2) (h : ¬Ascending α)
    (hD : D₀.FG)
    (hs : ∀ L : Subgroup G, (∀ b ∈ D₀, ∀ n : ℤ, (α ^ n) b ∈ L) → L = ⊤) :
    ∃ m : ℕ, 0 < m ∧ ∀ n ≥ m, ∀ g : G, ∀ x ∈ D₀, g*(α^n) x*g⁻¹ ∈ D₀ → x = 1 := by
  obtain ⟨U,Y,Z,hu,hd,hy,hm,hz,hn⟩ := symmetric_optimum α hD hs
  obtain ⟨m,hpos,hsep⟩ := separated_of_no_ascending hr h hu hd hy hm
  have hb : Banded α U := band_basis hr hu hd hy hm
  refine ⟨m,hpos,?_⟩
  intro n hmn g x hx he
  by_contra hne
  have hg := interval_malnormal hr hu hd hy hm hz hn hs (pow_in_band (hd hx) α n)
    (fun e => hne ((α^n).injective (e.trans (map_one _).symm))) (band_initial (hd he))
  have hr' : x ∈ returnGroup α U n g := in_return.mpr ⟨hd hx,hd he⟩
  have hne' : returnGroup α U n g ≠ ⊥ :=
    fun e => hne (Subgroup.mem_bot.mp (e ▸ hr'))
  obtain ⟨b,hb,hb'⟩ := hb.refine_le hg hne' hmn
  exact hne (hsep b hb x (hd hx) (in_return.mp (hb' hr')).2)

end Parafree.Coherence

end

/-!
## Freeness of B on K/(t^n B t^(-n)) for all sufficiently large n
-/

noncomputable section

namespace Parafree.Coherence

universe u

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {s : Splitting χ}

/-- We use left cosets. This is the translate occurring in the second
induced-module description in §5. -/
def moved (s : Splitting χ) (B : Subgroup χ.ker) (n : ℕ) :=
  B.map (action s ^ n).toMonoidHom

theorem moved_eq (B : Subgroup χ.ker) (n : ℕ) (g : χ.ker) :
    g ∈ moved s B n ↔ ∃ x ∈ B, s.t^n * x.val * (s.t^n)⁻¹ = g.val := by
  constructor
  · intro hg
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨x,hx,(action_pow s n x).symm⟩
  rintro ⟨x,hx,he⟩
  exact Subgroup.mem_map.mpr ⟨x,hx,Subtype.ext ((action_pow s n x).trans he)⟩

theorem cosets_free [Group.FG G] [IsFreeGroup χ.ker] (s : Splitting χ)
    (hr : ResiduallyP G 2) (ha : ¬Ascending (action s))
    {B : Subgroup χ.ker} (hB : B.FG) :
    ∃ m : ℕ, 0 < m ∧ ∀ n ≥ m, ∀ q : χ.ker ⧸ moved s B n, ∀ b : B,
      b.val • q = q → b = 1 := by
  obtain ⟨D,hD,hs⟩ := seed_fg s
  have hd : D ≤ D ⊔ B := le_sup_left
  have hb : B ≤ D ⊔ B := le_sup_right
  obtain ⟨m,hm,hsep⟩ := eventual_separation
    (Almost.on_subgroup hr χ.ker.subtype_injective) ha (hD.sup hB) (hs.mono hd)
  refine ⟨m,hm,?_⟩
  intro n hn q b he
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk (b.val * g) = (QuotientGroup.mk g : χ.ker ⧸ moved s B n) at he
  obtain ⟨x,hx,hx'⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp he.symm)
  have he' : g * (action s ^ n) x * g⁻¹ = b.val := by
    change (action s ^ n) x = g⁻¹ * (b.val * g) at hx'
    rw [hx',mul_inv_cancel_left,mul_inv_cancel_right]
  have hx1 := hsep n hn g x (hb hx) (he'.symm ▸ hb b.property)
  rw [hx1,map_one,mul_one,mul_inv_cancel] at he'
  exact Subtype.ext he'.symm

end Parafree.Coherence

namespace Parafree.Pro

universe u

open Fractions Coherence

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}

theorem Compatible.moving_subgroup [Group.FG G] (h : Compatible e M) (R : Prepared L A)
    (s : Splitting L.W.char) {B : Subgroup L.W.char.ker} (hB : B.FG) :
    ∃ m : ℕ, 0 < m ∧ ∀ n ≥ m, ∀ q : L.W.char.ker ⧸ moved s B n, ∀ b : B,
      b.val • q = q → b = 1 := by
  let _ := kernel_free h.injective R
  exact cosets_free s
    (Almost.on_subgroup (residual_sub h.injective 2 Nat.prime_two) (T.H m).subtype_injective)
    (h.no_ascending S L.W s) hB

end Parafree.Pro

end
