module

public import Parafree.HmlBandApproximation
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Bounded Laurent coefficients come from finitely many kernel cosets
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable (R : Prepared L A)


theorem supported {y : GroupRing G p} (h : Vanish R b (M.ρ y)) :
    Terms M.act {t | -b ≤ height R false t ∧ height R false t ≤ b} (M.ρ y) := by
  classical
  have ht := terms M S.prime y
  have hp : Poly M.act (T.N m) ⊤ (M.ρ y) := by
    generalize M.ρ y = d at ht ⊢
    induction ht with
    | zero => exact .zero
    | term n hg => exact .single hg (natCast_mem _ _)
    | add _ _ h₁ h₂ => exact h₁.add h₂
  have hi : M.ρ y ∈ S.ring 0 m := S.ring_terms m ht (by rw [T.start])
  obtain ⟨F,hF,hdisj,hn,he⟩ := S.finite_sum false le_top hp
  have hs (g : G) (hg : g ∈ F) :
      Terms M.act {t | -b ≤ height R false t ∧ height R false t ≤ b}
        (S.part false m g (M.ρ y)) := by
    have hc := hn _ hg
    have ht : -b ≤ height R false g := le_of_not_gt (fun hl => hc (h.2 _ _ hl))
    have hu : height R false g ≤ b := by
      by_contra! hlt
      apply hc
      rw [S.poly_sign false true g hp]
      exact h.2 _ _ (by rw [signs];omega)
    have hm : M.ρ y * M.act g⁻¹ ∈ S.ring 0 m :=
      mul_mem hi (S.ring_act m (by rw [T.start];exact Subgroup.mem_top _))
    apply ((S.mem_base.mp (S.trace_integral false m 0 hm)).right g).mono
    rintro _ ⟨t,ht',rfl⟩
    change -b ≤ height R false (t*g) ∧ height R false (t*g) ≤ b
    rw [kernel_left R (L.W.le_kernel ht')]
    exact ⟨ht,hu⟩
  rw [he]
  clear hn he hF hdisj
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero
  | insert g F hg ih =>
    rw [Finset.sum_insert hg]
    exact .add (hs _ (Finset.mem_insert_self _ _))
      (ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)))

theorem cosets (b : ℤ) :
    ∃ C : Set G, C.Finite ∧ ∀ g, -b ≤ height R false g → height R false g ≤ b →
      ∃ (k : L.W.char.ker) (t : G), t ∈ C ∧ g = kernelInclusion L.W.char k * t := by
  let f (z : ℤ × (G ⧸ T.H m)) := L.t^z.1 * R.r z.2
  let D := Set.Icc (-b) b ×ˢ (Set.univ : Set (G ⧸ T.H m))
  have hi : (Set.Icc (-b) b).Finite := by
    refine (Set.finite_range (fun n : Fin (b+b+1).toNat => (n.val : ℤ)-b)).subset ?_
    rintro a ⟨hl,hu⟩
    exact ⟨⟨(a+b).toNat,by omega⟩,by dsimp only;omega⟩
  have hd : D.Finite := hi.prod Set.finite_univ
  refine ⟨f '' D,hd.image _,fun g hl hu => ?_⟩
  let n := height R false g
  let i := idx R g
  let a := g * (R.r i)⁻¹
  have ha : a ∈ T.H m := idx_mem R g
  let v : T.H m := ⟨a * (L.t^n)⁻¹,
    (T.H m).mul_mem ha ((T.H m).inv_mem (L.power n).property)⟩
  have hv : v ∈ L.W.char.ker := by
    apply (L.ker_eq _).mpr
    change L.W.val (a * (L.t^n)⁻¹) = 0
    rw [L.W.diff ha (show L.t^n ∈ T.H m from (L.power n).property),L.value_power]
    exact sub_self n
  refine ⟨⟨v,hv⟩,f (n,i),⟨(n,i),⟨⟨hl,hu⟩,Set.mem_univ _⟩,rfl⟩,?_⟩
  change g = a * (L.t^n)⁻¹ * (L.t^n * R.r i)
  rw [← mul_assoc,inv_mul_cancel_right]
  exact (inv_mul_cancel_right _ _).symm

end Parafree.Pro.Band

end

/-!
## Finite modules containing all vectors in a prescribed range of heights
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable (R : Prepared L A)


theorem supported_induction (P : GroupRing G p → Prop) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (hr : ∀ g, -b ≤ height R false g → height R false g ≤ b → P (regular G p g))
    (y : GroupRing G p) (h : Vanish R b (M.ρ y)) : P y := by
  suffices hh : ∃ t, M.ρ t = M.ρ y ∧ P t by
    obtain ⟨t,he,ht⟩ := hh
    exact M.faithful he ▸ ht
  have ht := supported R h
  generalize M.ρ y = d at ht ⊢
  induction ht with
  | zero => exact ⟨0,map_zero _,hz⟩
  | @term g n hg =>
    refine ⟨n • regular G p g,?_,?_⟩
    · rw [map_nsmul,nsmul_eq_mul];rfl
    induction n with
    | zero => simpa only [zero_smul] using hz
    | succ n ih => rw [succ_nsmul]; exact ha _ _ ih (hr g hg.1 hg.2)
  | add _ _ h₁ h₂ =>
    obtain ⟨u,hu,h⟩ := h₁
    obtain ⟨v,hv,k⟩ := h₂
    exact ⟨u+v,by rw [map_add,hu,hv],ha _ _ h k⟩

abbrev Root (L : Window S m) := kernelInclusion L.W.char
abbrev Local (L : Window S m) (X : Type v) := Res (ZMod p) (Root L) X

theorem finite_band (ι : Type v) [Finite ι] (b : ℤ) :
    ∃ B : Submodule (GroupRing L.W.char.ker p) (Local L (ι → GroupRing G p)),
      B.FG ∧ ∀ x : ι → GroupRing G p, (∀ i, Vanish R b (M.ρ (x i))) →
        Res.of (ZMod p) (Root L) x ∈ B := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨C,hC,hc⟩ := cosets R b
  let e (i : ι) := (Pi.single i 1 : ι → GroupRing G p)
  let a (z : ι × G) := Res.of (ZMod p) (Root L) (regular G p z.2 • e z.1)
  let U := a '' (Set.univ ×ˢ C)
  let B := Submodule.span (GroupRing L.W.char.ker p) U
  refine ⟨B,Submodule.fg_span ((Set.finite_univ.prod hC).image _),fun x hx => ?_⟩
  have he : x = ∑ i, x i • e i := (row_decomp x).symm
  rw [he,map_sum]
  refine B.sum_mem fun i _ => ?_
  apply supported_induction R (fun y => Res.of (ZMod p) (Root L) (y • e i) ∈ B)
    _ _ _ (x i) (hx i)
  · rw [zero_smul,map_zero]; exact B.zero_mem
  · intro y z hy hz
    rw [add_smul,map_add]
    exact B.add_mem hy hz
  intro g hl hu
  obtain ⟨k,t,ht,rfl⟩ := hc g hl hu
  have hm : a (i,t) ∈ B := Submodule.subset_span ⟨(i,t),⟨Set.mem_univ _,ht⟩,rfl⟩
  have hk := B.smul_mem (unitVec (ZMod p) k) hm
  unfold a at hk
  rw [Res.vec,← mul_smul] at hk
  rw [map_mul]
  exact hk

end Parafree.Pro.Band

end

/-!
## Uniform approximation in a span over the division closure
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable {R : Prepared L A} {ι : Type v} {κ : Type w}


structure Setup (M : Model G p) where
  T : Tower G
  S : System T M
  m : ℕ
  L : Window S m
  A : Family M.act
  R : Prepared L A

def Plan (M : Model G p) (P : Setup M → Prop) : Prop :=
  ∃ E : Set M.D, E.Finite ∧ E ⊆ hull M.act ⊤ ∧
    ∀ C : Setup M, (∀ x ∈ E, Admissible C.R x) → P C

theorem Plan.all {P : ι → Setup M → Prop} [Finite ι] (h : ∀ i, Plan M (P i)) :
    Plan M (fun C => ∀ i, P i C) := by
  choose E hf he hp using h
  exact ⟨⋃ i, E i,Set.finite_iUnion hf,Set.iUnion_subset he,
    fun C hC i => hp i C (fun z hz => hC z (Set.mem_iUnion.mpr ⟨i,hz⟩))⟩

theorem Plan.and {P Q : Setup M → Prop} (hp : Plan M P) (hq : Plan M Q) :
    Plan M (fun C => P C ∧ Q C) := by
  obtain ⟨E,hf,he,h⟩ := hp
  obtain ⟨F,hg,hd,k⟩ := hq
  exact ⟨E ∪ F,hf.union hg,Set.union_subset he hd,fun C a =>
    ⟨h C (fun x hx => a x (Or.inl hx)),k C (fun x hx => a x (Or.inr hx))⟩⟩

theorem Plan.obtain_setup {α : Type u} [Group.FG G] [Nontrivial G] {e : G →* P α}
    (h : Compatible e M) {Q : Setup M → Prop} (hq : Plan M Q) : ∃ C, Q C := by
  obtain ⟨A⟩ := h.family
  obtain ⟨E,hf,he,hE⟩ := hq
  obtain ⟨s,rfl⟩ := hf.exists_finset_coe
  obtain ⟨T,S,m,L,R,_,_,ha⟩ := h.prepare_list A s (fun _ hx => he hx)
  exact ⟨⟨T,S,m,L,A,R⟩,hE _ (fun x hx => ha x hx)⟩

def Fits (R : Prepared L A) (b : ℤ)
    (J : Submodule (GroupRing G p) (ι → GroupRing G p)) (v : ι → M.D) : Prop :=
  ∃ j ∈ J, ∀ i, Vanish R b (v i - M.ρ (j i))

variable {J : Submodule (GroupRing G p) (ι → GroupRing G p)} {v w : ι → M.D}

theorem Fits.mono (h : Fits R a J v) (hle : a ≤ b) : Fits R b J v := by
  obtain ⟨j,hj,h⟩ := h
  exact ⟨j,hj,fun i => (h i).mono hle⟩

theorem Fits.zero : Fits R b J 0 :=
  ⟨0,J.zero_mem,fun i => by simp only [Pi.zero_apply,map_zero,sub_zero]; exact .zero⟩

theorem Fits.add (h : Fits R b J v) (k : Fits R b J w) : Fits R b J (v+w) := by
  obtain ⟨j,hj,h⟩ := h
  obtain ⟨l,hl,k⟩ := k
  refine ⟨j+l,J.add_mem hj hl,fun i => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,map_add,add_sub_add_comm]
  exact (h i).add (k i)

theorem Fits.sum (f : κ → ι → M.D) (s : Finset κ)
    (h : ∀ i, Fits R b J (f i)) : Fits R b J (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Parafree.Pro.Band

end

/-!
## Simultaneous bounded representatives for a semilinear map
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable {R : Prepared L A} {ι : Type v} {κ : Type w}


open Submodule

def FamilyFits (M : Model G p) (J : Submodule (GroupRing G p) (ι → GroupRing G p))
    (v : ι → M.D) : Prop :=
  ∃ E : Set M.D, E.Finite ∧ E ⊆ hull M.act ⊤ ∧ ∀ C : Setup M,
    ∃ b : ℤ, ∀ d : M.D, (∀ a ∈ E, Admissible C.R (d*a)) → Fits C.R b J (d • v)

variable {J : Submodule (GroupRing G p) (ι → GroupRing G p)} {v : ι → M.D}

theorem fit_span [Finite ι] (hv : v ∈ span (hull M.act ⊤) (row M.ρ '' (J : Set _))) :
    FamilyFits M J v := by
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨j,hj,rfl⟩ := hv
    refine ⟨{1},Set.finite_singleton _,Set.singleton_subset_iff.mpr (one_mem _),fun C => ?_⟩
    obtain ⟨b,hb⟩ := common (Q := fun i b =>
      ∀ x, Vanish C.R 0 x → Vanish C.R b (x*M.ρ (j i)))
      (fun i a b hab h x hx => (h x hx).mono hab) (fun i => right C.R (j i))
    refine ⟨b,fun d hd => ?_⟩
    have hh := hd 1 (Set.mem_singleton _)
    rw [mul_one] at hh
    obtain ⟨z,hz⟩ := hh.approximate
    refine ⟨z • j,J.smul_mem z hj,fun i => ?_⟩
    change Vanish _ _ (d*M.ρ (j i) - M.ρ (z*j i))
    rw [map_mul,← sub_mul]
    exact hb i _ hz
  | zero =>
    exact ⟨∅,Set.finite_empty,Set.empty_subset _,fun C =>
      ⟨0,fun d _ => by rw [smul_zero];exact .zero⟩⟩
  | add v w _ _ ih ik =>
    obtain ⟨E,hf,he,h⟩ := ih
    obtain ⟨F,hg,hd,k⟩ := ik
    refine ⟨E ∪ F,hf.union hg,Set.union_subset he hd,fun C => ?_⟩
    obtain ⟨a,ha⟩ := h C
    obtain ⟨b,hb⟩ := k C
    refine ⟨max a b,fun d h' => ?_⟩
    rw [smul_add]
    exact ((ha d (fun x hx => h' _ (Or.inl hx))).mono (le_max_left a b)).add
      ((hb d (fun x hx => h' _ (Or.inr hx))).mono (le_max_right a b))
  | smul a v _ ih =>
    obtain ⟨E,hf,he,h⟩ := ih
    refine ⟨(fun x => a.val*x) '' E,hf.image _,?_,fun C => ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact mul_mem a.property (he hx)
    obtain ⟨b,hb⟩ := h C
    refine ⟨b,fun d hd => ?_⟩
    change Fits _ _ _ (d • a.val • v)
    rw [← mul_smul]
    exact hb _ (fun x hx => by rw [mul_assoc]; exact hd _ ⟨x,hx,rfl⟩)

theorem fit_linear [Finite ι] [Finite κ] (f : (κ → GroupRing G p) →ₛₗ[M.ρ] (ι → M.D))
    (hf : ∀ x, f x ∈ span (hull M.act ⊤) (row M.ρ '' (J : Set _))) :
    Plan M (fun C => ∃ b : ℤ, ∀ x, Fits C.R b J (f x)) := by
  classical
  let _ := Fintype.ofFinite κ
  let e (i : κ) := (Pi.single i 1 : κ → GroupRing G p)
  have he (i : κ) : Plan M (fun C => ∃ b : ℤ,
      ∀ d : GroupRing G p, Fits C.R b J (M.ρ d • f (e i))) := by
    obtain ⟨E,hE,hs,h⟩ := fit_span (hf (e i))
    refine ⟨E,hE,hs,fun C hC => ?_⟩
    obtain ⟨b,hb⟩ := h C
    exact ⟨b,fun d => hb _ (fun a ha => (hC a ha).scale d)⟩
  obtain ⟨E,hE,hs,h⟩ := Plan.all he
  refine ⟨E,hE,hs,fun C hC => ?_⟩
  obtain ⟨b,hb⟩ := common (Q := fun i b => ∀ d : GroupRing G p, Fits C.R b J (M.ρ d • f (e i)))
    (fun i s t hst h d => (h d).mono hst) (h C hC)
  refine ⟨b,fun x => ?_⟩
  have eq := congrArg f (row_decomp x)
  rw [map_sum] at eq
  simp only [map_smulₛₗ f] at eq
  rw [← eq]
  exact Fits.sum _ _ (fun i => hb i (x i))

end Parafree.Pro.Band

end
