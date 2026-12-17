module

public import Parafree.RowSpace
public import Mathlib.Algebra.Module.Projective
public import Parafree.HmlLaurentChain
public import Parafree.HmlCyclicRefinement
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Restriction of division-valued functionals and scalar extension on finite rows
-/

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Submodule Finsupp

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V] {β : Type z}

/-- Surjectivity of restriction on semilinear functionals. -/
def DualOnto (ρ : R →+* D) (J : Submodule R V) : Prop :=
  ∀ f : J →ₛₗ[ρ] D, ∃ l : V →ₛₗ[ρ] D, ∀ x : J, l x.val = f x

/-- Injectivity of restriction on semilinear functionals. -/
def DualDense (ρ : R →+* D) (J : Submodule R V) : Prop :=
  ∀ l : V →ₛₗ[ρ] D, (∀ x ∈ J, l x = 0) → ∀ x, l x = 0

def DualIso (ρ : R →+* D) (J : Submodule R V) : Prop := DualOnto ρ J ∧ DualDense ρ J

theorem DualIso.unique {J : Submodule R V} (h : DualIso ρ J) (f : J →ₛₗ[ρ] D) :
    ∃! l : V →ₛₗ[ρ] D, ∀ x : J, l x.val = f x := by
  obtain ⟨l,hl⟩ := h.1 f
  refine ⟨l,hl,fun g hg => ?_⟩
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (h.2 (g-l) (fun y hy =>
    sub_eq_zero.mpr ((hg ⟨y,hy⟩).trans (hl _).symm)) x)

/-- Apply the specified embedding coordinatewise. -/
def row (ρ : R →+* D) : (β → R) →ₛₗ[ρ] (β → D) where
  toFun x i := ρ (x i)
  map_add' x y := funext (fun i => map_add ρ (x i) (y i))
  map_smul' a x := funext (fun i => map_mul ρ a (x i))

@[simp] theorem row_apply (x : β → R) (i : β) : row ρ x i = ρ (x i) := rfl

theorem row_injective (h : Function.Injective ρ) :
    Function.Injective (row (β := β) ρ) :=
  fun _ _ he => funext (fun i => h (congrFun he i))

theorem row_decomp [Fintype β] [DecidableEq β] (x : β → R) :
    ∑ i, x i • (Pi.single i 1 : β → R) = x := by
  ext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [smul_eq_mul]
  · intro i _ h
    simp [Pi.single_apply,Ne.symm h]
  · simp

theorem row_extend [Finite β] (l : (β → R) →ₛₗ[ρ] D) :
    ∃ L : (β → D) →ₗ[D] D, ∀ x, L (row ρ x) = l x := by
  classical
  let _ := Fintype.ofFinite β
  let L : (β → D) →ₗ[D] D :=
    { toFun := fun z => ∑ i, z i * l (Pi.single i 1)
      map_add' := by intro x y;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply] }
  refine ⟨L,fun x => ?_⟩
  have he := congrArg l (row_decomp x)
  rw [map_sum] at he
  simp only [map_smulₛₗ l,smul_eq_mul] at he
  exact he

theorem DualOnto.extend [Finite β] {J : Submodule R (β → R)} (h : DualOnto ρ J)
    (f : J →ₛₗ[ρ] D) :
    ∃ L : (β → D) →ₗ[D] D, ∀ x : J, L (row ρ x.val) = f x := by
  obtain ⟨l,hl⟩ := h f
  obtain ⟨L,hL⟩ := row_extend l
  exact ⟨L,fun x => (hL _).trans (hl x)⟩

theorem DualDense.span {J : Submodule R (β → R)} (h : DualDense ρ J)
    (K : Subfield D) (hk : ρ.range ≤ K.toSubring) (x : β → R) :
    row ρ x ∈ Submodule.span K (row ρ '' (J : Set (β → R))) := by
  by_contra hn
  obtain ⟨L,hL,hne⟩ := functional_not_mem hn
  let f : (β → R) →ₛₗ[ρ] D :=
    { toFun := fun y => (L (row ρ y)).val
      map_add' := by intro y z;rw [map_add,map_add];rfl
      map_smul' := by
        intro a y
        rw [map_smulₛₗ (row ρ)]
        let b : K := ⟨ρ a,hk ⟨a,rfl⟩⟩
        have he : ρ a • row ρ y = b • row ρ y := rfl
        rw [he,map_smul]
        rfl }
  have hf : ∀ y ∈ J, f y = 0 := by
    intro y hy
    change (L (row ρ y)).val = 0
    rw [hL _ (subset_span ⟨y,hy,rfl⟩)]
    rfl
  exact hne (Subtype.ext (h f hf x))

end Parafree.Fractions

end

/-!
## A finite set of denominators controlling all division-valued functionals
-/

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Submodule Finsupp

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V] {β : Type z}

variable {J J₀ : Submodule R (β → R)} {S : Subring D} {K : Subfield D}

/-- The vectors passing every linear test which is integral on the original rows. -/
def tested (ρ : R →+* D) (S : Subring D) (J : Submodule R (β → R)) : Set (β → D) :=
  {z | ∀ L : (β → D) →ₗ[D] D, (∀ x ∈ J, L (row ρ x) ∈ S) → L z ∈ S}

theorem tested_mono (ρ : R →+* D) (S : Subring D) (h : J₀ ≤ J) :
    tested ρ S J₀ ⊆ tested ρ S J :=
  fun _ hz L hl => hz L (fun x hx => hl _ (h hx))

theorem tested_mem (ρ : R →+* D) (S : Subring D) {x : β → R} (h : x ∈ J) :
    row ρ x ∈ tested ρ S J := fun L hl => hl x h

theorem tested_add {x y : β → D} (hx : x ∈ tested ρ S J) (hy : y ∈ tested ρ S J) :
    x+y ∈ tested ρ S J := by
  intro L hl
  rw [map_add]
  exact S.add_mem (hx L hl) (hy L hl)

theorem tested_smul {x : β → D} {a : D} (ha : a ∈ S) (hx : x ∈ tested ρ S J) :
    a • x ∈ tested ρ S J := by
  intro L hl
  rw [map_smul,smul_eq_mul]
  exact S.mul_mem ha (hx L hl)

theorem tested_span {v : β → D} (hv : v ∈ span K (row ρ '' (J : Set (β → R)))) :
    ∃ B : Set D, B.Finite ∧ B ⊆ K ∧ ∀ S : Subring D, B ⊆ S → v ∈ tested ρ S J := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨∅,Set.finite_empty,Set.empty_subset _,fun S _ => tested_mem _ _ hx⟩
  | zero =>
    exact ⟨∅,Set.finite_empty,Set.empty_subset _,fun S _ L _ => by rw [map_zero];exact S.zero_mem⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨A,hA,hA',ha⟩ := ih
    obtain ⟨B,hB,hB',hb⟩ := ik
    exact ⟨A ∪ B,hA.union hB,Set.union_subset hA' hB',fun S h =>
      tested_add (ha S (Set.Subset.trans Set.subset_union_left h))
        (hb S (Set.Subset.trans Set.subset_union_right h))⟩
  | smul a v _ ih =>
    obtain ⟨A,hA,hA',ha⟩ := ih
    refine ⟨insert a.val A,hA.insert _,Set.insert_subset a.property hA',fun S hs => ?_⟩
    exact tested_smul (hs (Set.mem_insert _ _)) (ha S (Set.Subset.trans (Set.subset_insert _ _) hs))

theorem DualDense.control [Finite β] (h : DualDense ρ J)
    (K : Subfield D) (hk : ρ.range ≤ K.toSubring) :
    ∃ B : Set D, B.Finite ∧ B ⊆ K ∧ ∀ S : Subring D, ρ.range ≤ S → B ⊆ S →
      ∀ x : β → R, row ρ x ∈ tested ρ S J := by
  classical
  let _ := Fintype.ofFinite β
  choose B hf hb ht using fun i : β => tested_span (h.span K hk (Pi.single i 1))
  refine ⟨⋃ i, B i,Set.finite_iUnion hf,Set.iUnion_subset hb,fun S hρ hS x => ?_⟩
  have he := congrArg (row ρ) (row_decomp x)
  rw [map_sum] at he
  rw [← he]
  intro L hl
  rw [map_sum]
  refine S.sum_mem (fun i _ => ?_)
  rw [map_smulₛₗ (row ρ),map_smul,smul_eq_mul]
  exact S.mul_mem (hρ ⟨_,rfl⟩) (ht i S (Set.Subset.trans (Set.subset_iUnion _ i) hS) L hl)

end Parafree.Fractions

end

/-!
## A projective splitting reconstructed from its scalar coordinates
-/

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Submodule Finsupp

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V] {β : Type z}

variable {J : Submodule R (β → R)}

def rowEval (ρ : R →+* D) (J : Submodule R (β → R)) :
    (J →₀ D) →ₗ[D] (β → D) :=
  linearCombination D (fun j : J => row ρ j.val)

theorem rowEval_transport (ρ : R →+* D) (u : J →₀ R) :
    rowEval ρ J (transport ρ u) =
      row ρ ((linearCombination R (id : J → J)) u).val := by
  induction u using Finsupp.induction_linear with
  | zero =>
    have h : transport ρ (0 : J →₀ R) = 0 := by ext;simp [transport_apply]
    rw [h,map_zero,map_zero,Submodule.coe_zero,map_zero]
  | add u v hu hv =>
    rw [transport_add,map_add,hu,hv,map_add,Submodule.coe_add,map_add]
  | single j r =>
    rw [transport_single,rowEval,linearCombination_single,linearCombination_single,
      Submodule.coe_smul_of_tower,map_smulₛₗ (row ρ)]
    rfl

theorem transport_preimage {ι : Type*} (hi : Function.Injective ρ) (w : ι →₀ D)
    (hw : ∀ i, w i ∈ ρ.range) : ∃ v : ι →₀ R, transport ρ v = w := by
  let f : D → R := Function.invFun ρ
  have he (r) : f (ρ r) = r := Function.leftInverse_invFun hi r
  have hz : f 0 = 0 := by simpa only [map_zero] using he 0
  refine ⟨w.mapRange f hz,?_⟩
  ext i
  rw [transport_apply,Finsupp.mapRange_apply]
  obtain ⟨r,hr⟩ := hw i
  rw [← hr,he]

theorem DualOnto.coordinates [Finite β] (ho : DualOnto ρ J)
    (s : J →ₗ[R] (J →₀ R)) :
    ∃ E : J → (β → D) →ₗ[D] D, ∀ i j : J, E i (row ρ j.val) = ρ (s j i) := by
  let f (i : J) : J →ₛₗ[ρ] D :=
    { toFun := fun j => ρ (s j i)
      map_add' := by intro x y;rw [map_add,Finsupp.add_apply,map_add]
      map_smul' := by
        intro a x
        rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
        rfl }
  choose E hE using fun i => ho.extend (f i)
  exact ⟨E,hE⟩

theorem split_span (s : J →ₗ[R] J →₀ R)
    (hs : Function.LeftInverse (linearCombination R (id : J → J)) s)
    (E : J → (β → D) →ₗ[D] D) (he : ∀ i j : J, E i (row ρ j.val) = ρ (s j i))
    {K : Subfield D} {v : β → D}
    (hv : v ∈ span K (row ρ '' (J : Set (β → R)))) :
    ∃ w : J →₀ D, rowEval ρ J w = v ∧ ∀ i, w i = E i v := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    let j : J := ⟨x,hx⟩
    exact ⟨transport ρ (s j),by rw [rowEval_transport,hs],
      fun i => (transport_apply _ _ _).trans (he i j).symm⟩
  | zero => exact ⟨0,map_zero _,fun i => (map_zero _).symm⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨w,rfl,hw⟩ := ih
    obtain ⟨u,rfl,hu⟩ := ik
    exact ⟨w+u,map_add _ _ _,fun i => by rw [Finsupp.add_apply,hw,hu,map_add]⟩
  | smul a v _ ih =>
    obtain ⟨w,rfl,hw⟩ := ih
    refine ⟨a.val • w,map_smul _ _ _,fun i => ?_⟩
    change (a.val • w) i = E i (a.val • rowEval ρ J w)
    rw [Finsupp.smul_apply,hw,map_smul]

theorem DualIso.recover [Finite β] (h : DualIso ρ J) (hp : Module.Projective R J)
    (hi : Function.Injective ρ) {x : β → R}
    (hx : row ρ x ∈ tested ρ ρ.range J) : x ∈ J := by
  obtain ⟨s,hs⟩ := Module.projective_def.mp hp
  obtain ⟨E,he⟩ := h.1.coordinates s
  have hk : ρ.range ≤ (⊤ : Subfield D).toSubring := fun _ _ => trivial
  obtain ⟨w,hw,hv⟩ := split_span s hs E he (h.2.span ⊤ hk x)
  obtain ⟨z,rfl⟩ := transport_preimage hi w (fun i => by
    rw [hv]
    exact hx (E i) (fun y hy => ⟨_,(he i ⟨y,hy⟩).symm⟩))
  rw [rowEval_transport] at hw
  rw [← row_injective hi hw]
  exact Subtype.property _

end Parafree.Fractions

end

/-!
## Stabilization of projective submodules full over the common division ring
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G D : Type u} [Group G] [DivisionRing D]
  {σ : G →* D} {H J N : Subgroup G} {x y a b : D} {m n : ℕ}

variable {β : Type*} {R : Type u} [Ring R] {ρ : R →+* D}
  {S C : Subring D} {J₀ : Submodule R (β → R)}

theorem tested_part (hs : ρ.range ≤ S) (J : Submodule R (β → R)) :
    FreePart S (tested ρ S J) where
  inside hz t := hz (LinearMap.proj t) (fun x _ => hs ⟨x t,rfl⟩)
  zero := fun l _ => by rw [map_zero];exact S.zero_mem
  sub hx hy := fun l hl => by rw [map_sub];exact S.sub_mem (hx l hl) (hy l hl)
  left ha hx := tested_smul ha hx

theorem tested_inter (hc : ρ.range ≤ C) (hs : ρ.range ≤ S)
    (h : ∀ a ∈ C, a ∈ S → a ∈ ρ.range) {x : β → R}
    (h₁ : row ρ x ∈ tested ρ C J₀) (h₂ : row ρ x ∈ tested ρ S J₀) :
    row ρ x ∈ tested ρ ρ.range J₀ := fun l hl =>
  h _ (h₁ l (fun y hy => hc (hl y hy))) (h₂ l (fun y hy => hs (hl y hy)))

theorem stabilize_of_control [Finite β] {ι : Type u} [Nonempty ι]
    (I : ι → Submodule R (β → R)) (hd : Directed (· ≤ ·) I)
    (hi : Function.Injective ρ) (hp : ∀ i, Module.Projective R (I i))
    (hf : ∀ i, DualIso ρ (I i))
    (hc : ρ.range ≤ C) (hs : ρ.range ≤ S) (ha : LeftChain S)
    (h : ∀ a ∈ C, a ∈ S → a ∈ ρ.range)
    (j : ι) (ht : ∀ x : β → R, row ρ x ∈ tested ρ C (I j)) :
    ∃ i, ∀ k, I k ≤ I i := by
  let T (i : ι) := tested ρ S (I i)
  have hdir : Directed (· ⊆ ·) T := by
    intro i k
    obtain ⟨l,h₁,h₂⟩ := hd i k
    exact ⟨l,tested_mono _ _ h₁,tested_mono _ _ h₂⟩
  obtain ⟨i,hi'⟩ := ha.power T (fun i => tested_part hs (I i)) hdir
  obtain ⟨l,hl,hl'⟩ := hd i j
  refine ⟨l,fun k x hx => (hf l).recover (hp l) hi ?_⟩
  exact tested_inter hc hs h (tested_mono _ _ hl' (ht x))
    (tested_mono _ _ hl (hi' k (tested_mem ρ S hx)))

variable {p : ℕ} {M : Model G p}

theorem Refinement.stabilization (P : Refinement M) [Finite β] {ι : Type u} [Nonempty ι]
    (I : ι → Submodule (GroupRing G p) (β → GroupRing G p)) (hd : Directed (· ≤ ·) I)
    (hp : ∀ i, Module.Projective (GroupRing G p) (I i)) (hf : ∀ i, DualIso M.ρ (I i)) :
    ∃ i, ∀ k, I k ≤ I i := by
  classical
  let j : ι := Classical.arbitrary _
  have hk : M.ρ.range ≤ (hull M.act ⊤).toSubring :=
    P.range_le _ (fun g => in_hull (Subgroup.mem_top g))
  obtain ⟨B,hB,hk',ht⟩ := (hf j).2.control _ hk
  obtain ⟨N,hN,⟨F⟩,C,hc,hB',hh⟩ := P.finite_division hB hk'
  letI := hN
  have hs : M.ρ.range ≤ polynomials M.act N ⊤ :=
    P.range_le _ (fun g => Poly.act (Subgroup.mem_top g))
  exact stabilize_of_control I hd M.faithful hp hf hc hs (F.chain _) hh j (ht C hc hB')

/-- Lemma 4.1. The scalar extension condition is given by the bijective restriction
of division-valued functionals. We may work inside any subgroup of the completion. -/
theorem _root_.Parafree.Pro.Compatible.lemma41 {α : Type u} {e : G →* Pro.P α}
    (P : Pro.Compatible e M) [Finite β] {ι : Type u} [Nonempty ι]
    (I : ι → Submodule (GroupRing G p) (β → GroupRing G p)) (hd : Directed (· ≤ ·) I)
    (hp : ∀ i, Module.Projective (GroupRing G p) (I i)) (hf : ∀ i, DualIso M.ρ (I i)) :
    ∃ i, ∀ k, I k ≤ I i := P.refinement.stabilization I hd hp hf

end Parafree.Fractions

end

/-!
## Extension of scalars over a possibly noncommutative group algebra
-/

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Submodule Finsupp

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V] {β : Type z}

namespace DScalar

variable (ρ V)

def relations : Submodule D (V →₀ D) :=
  span D ((Set.range fun t : V × V =>
    single (t.1 + t.2) (1:D) - (single t.1 1 + single t.2 1)) ∪
    Set.range (fun t : R × V => single (t.1 • t.2) (1:D) - ρ t.1 • single t.2 1))

/-- The extension of scalars D ⊗[R] V, with R acting on D on the right via ρ. -/
abbrev Space := (V →₀ D) ⧸ relations ρ V

def unit : V →ₛₗ[ρ] Space ρ V where
  toFun v := (relations ρ V).mkQ (single v 1)
  map_add' x y := by
    rw [← map_add]
    exact (Submodule.Quotient.eq _).mpr (subset_span (Or.inl ⟨(x,y),rfl⟩))
  map_smul' a v := by
    rw [← map_smul]
    exact (Submodule.Quotient.eq _).mpr (subset_span (Or.inr ⟨(a,v),rfl⟩))

variable {ρ V} {W : Type z} [AddCommGroup W] [Module D W]

def pure (ρ : R →+* D) (d : D) (v : V) : Space ρ V := d • unit ρ V v

theorem balanced (d : D) (r : R) (v : V) :
    pure ρ (d * ρ r) v = pure ρ d (r • v) := by
  rw [pure,pure,map_smulₛₗ,mul_smul]

theorem relations_le (f : V →ₛₗ[ρ] W) :
    relations ρ V ≤ LinearMap.ker (linearCombination D (fun v => f v)) := by
  apply span_le.mpr
  rintro _ (⟨⟨x,y⟩,rfl⟩|⟨⟨a,y⟩,rfl⟩)
  · rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add]
    simp only [linearCombination_single,one_smul,map_add,sub_self]
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_smul]
  simp only [linearCombination_single,one_smul,map_smulₛₗ f,sub_self]

def lift (f : V →ₛₗ[ρ] W) : Space ρ V →ₗ[D] W :=
  (relations ρ V).liftQ (linearCombination D (fun v => f v)) (relations_le f)

@[simp] theorem lift_unit (f : V →ₛₗ[ρ] W) (x : V) :
    lift f (unit ρ V x) = f x := by
  change linearCombination D (fun v => f v) (single x 1) = _
  rw [linearCombination_single,one_smul]

theorem ext {l m : Space ρ V →ₗ[D] W}
    (h : ∀ x, l (unit ρ V x) = m (unit ρ V x)) : l = m := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relations ρ V).mkQ_surjective x
  exact DFunLike.congr_fun
    ((Finsupp.basisSingleOne (R := D) (ι := V)).ext
      (f₁ := l.comp (relations ρ V).mkQ) (f₂ := m.comp (relations ρ V).mkQ) h) v

theorem universal (f : V →ₛₗ[ρ] W) :
    ∃! l : Space ρ V →ₗ[D] W, ∀ v, l (unit ρ V v) = f v :=
  ⟨lift f,lift_unit f,fun _ hl => ext fun x => (hl x).trans (lift_unit f x).symm⟩

theorem span_unit (ρ : R →+* D) (V : Type w) [AddCommGroup V] [Module R V] :
    span D (Set.range (unit ρ V)) = ⊤ := by
  apply top_unique
  intro x _
  by_contra hn
  obtain ⟨l,hl,hne⟩ := functional_not_mem hn
  have he : l = 0 := ext (fun v => hl _ (subset_span (Set.mem_range_self v)))
  exact hne (by rw [he];rfl)

end DScalar

end Parafree.Fractions

end

/-!
## The tensor form of the stabilization lemma
-/

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Submodule Finsupp

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V] {β : Type z}

namespace DScalar

def rows (ρ : R →+* D) (J : Submodule R (β → R)) :
    Space ρ J →ₗ[D] (β → D) :=
  lift ((row ρ).comp J.subtype)

variable {J : Submodule R (β → R)}

@[simp] theorem rows_unit (x : J) : rows ρ J (unit ρ J x) = row ρ x.val :=
  lift_unit _ _

theorem dual_of_rows [Finite β] (h : Function.Bijective (rows ρ J)) : DualIso ρ J := by
  let e := LinearEquiv.ofBijective (rows ρ J) h
  constructor
  · intro f
    let L := (lift f).comp e.symm.toLinearMap
    refine ⟨L.comp (row ρ),fun x => ?_⟩
    change lift f (e.symm (row ρ x.val)) = f x
    rw [← rows_unit]
    exact (congrArg (lift f) (e.symm_apply_apply _)).trans (lift_unit f x)
  intro f hf x
  obtain ⟨L,hL⟩ := row_extend f
  have he : L.comp (rows ρ J) = 0 := by
    refine ext (fun y => ?_)
    rw [LinearMap.comp_apply,rows_unit,hL,hf _ y.property]
    rfl
  obtain ⟨t,ht⟩ := h.2 (row ρ x)
  rw [← hL,← ht]
  exact DFunLike.congr_fun he t

theorem rows_injective [Finite β] (h : DualOnto ρ J) : Function.Injective (rows ρ J) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨l,_,hl⟩ := functional_not_mem (D := D)
    (show x ∉ (⊥ : Submodule D (Space ρ J)) by simpa using hn)
  obtain ⟨L,hL⟩ := h.extend (l.comp (unit ρ J))
  have he : L.comp (rows ρ J) = l := by
    refine ext (fun y => ?_)
    rw [LinearMap.comp_apply,rows_unit,hL]
    rfl
  exact hl (by rw [← he,LinearMap.comp_apply,hx,map_zero])

theorem rows_surjective [Finite β] (h : DualDense ρ J) : Function.Surjective (rows ρ J) := by
  classical
  let _ := Fintype.ofFinite β
  intro x
  change x ∈ LinearMap.range (rows ρ J)
  by_contra hn
  obtain ⟨L,hL,hl⟩ := functional_not_mem hn
  have hf : ∀ y, L (row ρ y) = 0 :=
    h (L.comp (row ρ)) (fun y hy => hL _ ⟨unit ρ J ⟨y,hy⟩,rows_unit _⟩)
  apply hl
  have hu (i : β) : row ρ (Pi.single i 1) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply,apply_ite ρ]
  rw [← row_decomp x,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,← hu i,hf,smul_zero]

theorem rows_iff [Finite β] : Function.Bijective (rows ρ J) ↔ DualIso ρ J :=
  ⟨dual_of_rows,fun h => ⟨rows_injective h.1,rows_surjective h.2⟩⟩

end DScalar

variable {G α : Type u} [Group G] {p : ℕ} {M : Model G p}

/-- Lemma 4.1 in terms of the map induced by inclusion on the actual extended module. -/
theorem _root_.Parafree.Pro.Compatible.stabilization {e : G →* Pro.P α}
    (P : Pro.Compatible e M) [Finite β] {ι : Type u} [Nonempty ι]
    (I : ι → Submodule (GroupRing G p) (β → GroupRing G p)) (hd : Directed (· ≤ ·) I)
    (hp : ∀ i, Module.Projective (GroupRing G p) (I i))
    (hf : ∀ i, Function.Bijective (DScalar.rows M.ρ (I i))) :
    ∃ i, (⨆ k, I k) = I i := by
  obtain ⟨i,hi⟩ := P.lemma41 I hd hp (fun i => DScalar.rows_iff.mp (hf i))
  exact ⟨i,le_antisymm (iSup_le hi) (le_iSup I i)⟩

end Parafree.Fractions

end

/-!
## Descent of finite generation for projectives along a faithful scalar embedding
-/

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Submodule Finsupp

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V] {β : Type z}

namespace DScalar

def emb (ρ : R →+* D) (s : V →ₗ[R] V →₀ R) : V →ₛₗ[ρ] (V →₀ D) where
  toFun v := transport ρ (s v)
  map_add' v w := by rw [map_add,transport_add]
  map_smul' a v := by rw [map_smul,transport_smul]

omit [AddCommGroup V] in
theorem finite_support {W : Type z} [AddCommGroup W] [Module D W] [Module.Finite D W]
    (l : W →ₗ[D] (V →₀ D)) : ∃ T : Finset V, ∀ w, (l w).support ⊆ T := by
  classical
  obtain ⟨A,hA⟩ := Module.Finite.fg_top (R := D) (M := W)
  let T := A.biUnion (fun x => (l x).support)
  refine ⟨T,fun w => ?_⟩
  have hw : w ∈ span D (A : Set W) := by rw [hA];exact mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => exact fun i hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
  | zero => simp
  | add x y _ _ ih ik =>
    rw [map_add]
    exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset ih ik)
  | smul a v _ ih =>
    rw [map_smul]
    exact Finset.Subset.trans Finsupp.support_smul ih

theorem finite_of_projective (hρ : Function.Injective ρ) (hV : Module.Projective R V)
    [Module.Finite D (Space ρ V)] : Module.Finite R V := by
  classical
  obtain ⟨s,hs⟩ := Module.projective_def.mp hV
  obtain ⟨T,hT⟩ := finite_support (lift (emb ρ s))
  refine ⟨T,top_unique (fun v _ => ?_)⟩
  have hsub : (s v).support ⊆ T := by
    have hh := hT (unit ρ V v)
    rw [lift_unit] at hh
    intro i hi
    refine hh (Finsupp.mem_support_iff.mpr ?_)
    exact fun he => (Finsupp.mem_support_iff.mp hi)
      (hρ ((show ρ (s v i) = 0 from he).trans (map_zero ρ).symm))
  have he : linearCombination R (id : V → V) (s v) = v := hs v
  rw [← he,linearCombination_apply,Finsupp.sum]
  exact sum_mem fun i hi => Submodule.smul_mem _ _ (subset_span (hsub hi))

end DScalar

theorem DualOnto.finite [Finite β] {J : Submodule R (β → R)} (h : DualOnto ρ J)
    (hi : Function.Injective ρ) (hp : Module.Projective R J) : Module.Finite R J := by
  have : Module.Finite D (DScalar.Space ρ J) :=
    Module.Finite.of_injective _ (DScalar.rows_injective h)
  exact DScalar.finite_of_projective hi hp

end Parafree.Fractions

end
