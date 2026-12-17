module

public import Parafree.HmlLevineSurgery
public import Parafree.HmlTheoremB
public import Parafree.HmlBarMap
public import Parafree.HmlStallingsCochran
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Normal generation at the finite stages of the algebraic closure
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Acyclic LocalStages

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {j : G →* B}
  {H L : Subgroup B}

def NormalBasis (j : G →* B) := Subgroup.normalClosure (Set.range j) = ⊤

theorem NormalBasis.kill (h : NormalBasis j) {v : B →* V} (hv : ∀ a, v (j a) = 1)
    (x : B) : v x = 1 := by
  have he : Subgroup.normalClosure (Set.range j) ≤ v.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,rfl⟩
    exact hv a
  rw [h] at he
  exact he (Subgroup.mem_top x)

theorem normal_iff : NormalBasis j ↔ ∀ (T : Type) [Group T] (f : B →* T),
    (∀ a, f (j a) = 1) → ∀ x, f x = 1 := by
  refine ⟨fun h _ _ _ => h.kill,fun h => ?_⟩
  let N := Subgroup.normalClosure (Set.range j)
  exact top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp
    (h _ (QuotientGroup.mk' N) (fun a =>
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨a,rfl⟩)) x)

theorem NormalBasis.full (h : NormalBasis j) : Full j := by
  let e := (Abelianization.of : B →* Abelianization B)
  let N := (e.comp j).range
  let p := QuotientGroup.mk' N
  intro x
  have hq : ∀ a, p (e (j a)) = 1 :=
    fun a => (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp (h.kill (v := p.comp e) hq x)

theorem NormalBasis.map {q : B →* V} (h : NormalBasis j) (hq : Function.Surjective q) :
    NormalBasis (q.comp j) := by
  apply normal_iff.mpr
  intro T _ f hf x
  obtain ⟨y,rfl⟩ := hq x
  exact h.kill (v := f.comp q) hf y

structure Piece (j : G →* B) (H : Subgroup B) : Prop where
  fg : H.FG
  contains : ∀ a, j a ∈ H
  normal : NormalBasis (restrict contains)

theorem Piece.good (h : Piece j H) : Good j H := ⟨h.fg,h.contains,h.normal.full⟩

theorem initial [Group.FG G] : Piece j j.range := by
  refine ⟨(LocalStages.initial (j := j)).fg,fun a => ⟨a,rfl⟩,normal_iff.mpr ?_⟩
  intro T _ f hf x
  obtain ⟨a,ha⟩ := x.property
  exact (congrArg f (show x = restrict _ a from Subtype.ext ha.symm)).trans (hf a)

theorem Piece.kill (h : Piece j H) {M : Subgroup B} (i : H ≤ M)
    {f : M →* V} (hf : ∀ a, f ⟨j a,i (h.contains a)⟩ = 1) (x : M) (hx : x.val ∈ H) :
    f x = 1 :=
  h.normal.kill (v := f.comp (Subgroup.inclusion i)) hf ⟨x.val,hx⟩

theorem Piece.sup (h : Piece j H) (k : Piece j L) : Piece j (H ⊔ L) := by
  refine ⟨h.fg.sup k.fg,(h.good.sup k.good).contains,normal_iff.mpr ?_⟩
  intro T _ f hf x
  have he : H ⊔ L ≤ f.ker.map (H ⊔ L).subtype :=
    sup_le (fun y hy => ⟨⟨y,Subgroup.mem_sup_left hy⟩,
      h.kill le_sup_left (f := f) hf _ hy,rfl⟩)
      (fun y hy => ⟨⟨y,Subgroup.mem_sup_right hy⟩,k.kill le_sup_right (f := f) hf _ hy,rfl⟩)
  obtain ⟨y,hy,he⟩ := he x.property
  exact (congrArg f (show x = y from Subtype.ext he.symm)).trans hy

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Every finite set of the algebraic closure lies in a normally generated stage
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Acyclic LocalStages

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {j : G →* B}
  {H L : Subgroup B}

theorem Piece.adjoin {C I : Type} [Finite I] (h : Piece j H) (c : C → H)
    {w : I → Word C I} (hw : Contractible w) {x : I → B}
    (hx : Solves (H.subtype ∘ c) w x) :
    Piece j (H ⊔ Subgroup.closure (Set.range x)) := by
  let M := H ⊔ Subgroup.closure (Set.range x)
  let a := h.good.adjoin c hw.balanced hx
  refine ⟨a.fg,a.contains,normal_iff.mpr ?_⟩
  intro T _ f hf u
  let i : H ≤ M := le_sup_left
  let t := Subgroup.inclusion i
  let y (k : I) : M := ⟨x k,Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self k))⟩
  have hy : Solves (t ∘ c) w y := by
    intro k
    apply M.subtype_injective
    rw [eval_map]
    exact hx k
  have hf' (v : H) : f (t v) = 1 := h.kill i (f := f) hf _ v.property
  have he : evaluate (f ∘ (t ∘ c)) (f ∘ y) = (FreeGroup.lift (f ∘ y)).comp (dropConstants C I) := by
    apply FreeGroup.ext_hom
    rintro (a|k)
    · rw [eval_const,Function.comp_apply,Function.comp_apply,hf',
        MonoidHom.comp_apply,dropConstants,eval_const,map_one]
    rw [eval_var,MonoidHom.comp_apply,dropConstants,eval_var,FreeGroup.lift_apply_of]
  have hm : M ≤ f.ker.map M.subtype := by
    refine sup_le (fun z hz => ⟨t ⟨z,hz⟩,hf' _,rfl⟩) ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨k,rfl⟩
    refine ⟨y k,?_,rfl⟩
    change f (y k) = 1
    rw [hy k,eval_map,he,MonoidHom.comp_apply,hw k,map_one]
  obtain ⟨v,hv,he⟩ := hm u.property
  exact (congrArg f (show u = v from Subtype.ext he.symm)).trans hv

variable (j) [Group.FG G]

def pieces : Subgroup B where
  carrier := {x | ∃ H, Piece j H ∧ x ∈ H}
  one_mem' := ⟨_,initial,j.range.one_mem⟩
  inv_mem' := by
    rintro x ⟨H,h,hx⟩
    exact ⟨H,h,H.inv_mem hx⟩
  mul_mem' := by
    rintro x y ⟨H,h,hx⟩ ⟨L,k,hy⟩
    exact ⟨_,h.sup k,(H ⊔ L).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)⟩

variable {j}

theorem Piece.le_core (h : Piece j H) : H ≤ pieces j := fun _ hx => ⟨_,h,hx⟩

def Piece.into (h : Piece j H) : H →* pieces j := Subgroup.inclusion h.le_core

def inclusion (j : G →* B) : G →* pieces j :=
  LocalStages.restrict (fun a => (initial (j := j)).le_core ((initial (j := j)).contains a))

theorem stage (S : Finset (pieces j)) :
    ∃ H : Subgroup B, Piece j H ∧ ∀ x ∈ S, (x : B) ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,initial,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨H,h,ha⟩ := a.property
    obtain ⟨L,k,hL⟩ := ih
    refine ⟨_,h.sup k,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Subgroup.mem_sup_left ha
    · exact Subgroup.mem_sup_right (hL _ hx)

variable {C I : Type}

theorem coefficients [Finite I] (c : C → pieces j) (w : I → Word C I) :
    ∃ (H : Subgroup B) (_ : Piece j H) (d : C → H),
      ∀ (x : I → B) i, evaluate (H.subtype ∘ d) x (w i) =
        evaluate ((pieces j).subtype ∘ c) x (w i) := by
  classical
  let _ := Fintype.ofFinite I
  choose S hS using fun i => finite_letters (w i)
  let t : C ⊕ I → pieces j := Sum.elim c (fun _ => 1)
  let U := Finset.univ.biUnion S
  obtain ⟨H,h,ht⟩ := stage (U.image t)
  let d : C → H := fun a => if ha : (c a).val ∈ H then ⟨_,ha⟩ else 1
  let r : Word C I →* Word C I := FreeGroup.lift fun v =>
    if (t v).val ∈ H then FreeGroup.of v else 1
  have hr (i : I) : r (w i) = w i := by
    apply hS i r
    intro v hv
    have hu : v ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
    simp only [r,FreeGroup.lift_apply_of,if_pos (ht _ (Finset.mem_image_of_mem t hu))]
  refine ⟨H,h,d,fun x i => ?_⟩
  have he : evaluate (H.subtype ∘ d) x = (evaluate ((pieces j).subtype ∘ c) x).comp r := by
    apply FreeGroup.ext_hom
    rintro (a|j)
    · by_cases ha : (c a).val ∈ H <;> simp [r,d,t,ha]
    · simp [r,t]
  rw [he,MonoidHom.comp_apply,hr]

theorem stable [Finite I] (c : C → pieces j) {w : I → Word C I}
    (hw : Contractible w) {x : I → B} (hx : Solves ((pieces j).subtype ∘ c) w x) :
    ∀ i, x i ∈ pieces j := by
  obtain ⟨H,h,d,hd⟩ := coefficients c w
  have he : Solves (H.subtype ∘ d) w x := fun i => (hx i).trans (hd x i).symm
  intro i
  exact (h.adjoin d hw he).le_core
    (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self i)))



theorem stable_pieces : Stable .algebraic (pieces j) := by
  intro C I _ c hc w hw x hx
  exact stable (fun a => ⟨c a,hc a⟩) hw hx

theorem covered (hj : AlgebraicClosure j) (S : Finset B) :
    ∃ H, Piece j H ∧ ∀ x ∈ S, x ∈ H := by
  classical
  have hc : Closed .algebraic (pieces j) := stable_pieces.closed hj.1
  obtain ⟨f,hf,_⟩ := hj.2 _ hc (inclusion j)
  have he : (pieces j).subtype.comp f = MonoidHom.id B := (hj.2 _ hj.1 j).unique
    (by rw [MonoidHom.comp_assoc,hf];rfl) rfl
  obtain ⟨H,hH,hh⟩ := stage (j := j) (S.image f)
  refine ⟨H,hH,fun x hx => ?_⟩
  have h : (pieces j).subtype (f x) ∈ H := hh _ (Finset.mem_image_of_mem f hx)
  rwa [show (pieces j).subtype (f x) = x from DFunLike.congr_fun he x] at h

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Finite homotopy types under the original free group
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Acyclic LocalStages

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {j : G →* B}
  {H L : Subgroup B}

open Classifying CategoryTheory CategoryTheory.Limits

variable {α : Type} [Finite α] {b : FreeGroup α →* B}

/-- At any of the finite stages the map out of the free group has normally
generating image and induces an isomorphism in degree one. The target has
a finite classifying space and no higher homology. -/
theorem finite_stages (hb : AlgebraicClosure b) (S : Finset B) :
    ∃ (H : Subgroup B) (a : FreeGroup α →* H),
      (∀ x ∈ S, x ∈ H) ∧ H.subtype.comp a = b ∧ Group.FG H ∧
      NormalBasis a ∧ IsIso (Orr.inducedH a 1) ∧
      IsParafree H (Nat.card α) ∧ FiniteModel H ∧
      ∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Orr.trivial H) n) := by
  obtain ⟨H,h,hs⟩ := covered hb S
  obtain ⟨⟨p,⟨hp,hi⟩,_⟩,_⟩ := (corollaryE1_groups α .algebraic).2 B b hb
  let a := restrict h.contains
  let e := p.comp H.subtype
  have he (x) : e (a x) = unit _ x := DFunLike.congr_fun hp x
  let _ := (Group.fg_iff_subgroup_fg _).mpr h.fg
  have hq := h.normal.full.parafree (hi.comp H.subtype_injective) he
  obtain ⟨hf,_,hz⟩ := corollaryB2 hq
  exact ⟨H,a,hs,rfl,inferInstance,h.normal,Orr.h_one _ h.normal.full e he,hq,hf,hz⟩

theorem finite_aspherical_stages (α : Type) [Finite α]
    (S : Finset (model .algebraic (FreeGroup α))) :
    ∃ (H : Subgroup (model .algebraic (FreeGroup α))) (a : FreeGroup α →* H),
      (∀ x ∈ S, x ∈ H) ∧ H.subtype.comp a = canonical .algebraic (FreeGroup α) ∧
      Group.FG H ∧ NormalBasis a ∧ IsIso (Orr.inducedH a 1) ∧
      IsParafree H (Nat.card α) ∧ FiniteModel H ∧
      ∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Orr.trivial H) n) :=
  finite_stages (corollaryE1_groups α .algebraic).1 S

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Algebraic closure as a local target of classifying maps
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Acyclic LocalStages

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {j : G →* B}
  {H L : Subgroup B}

/-- No continuity hypotheses on homomorphisms are involved. -/
theorem extend_completion (h : Orr.Stages j) (f : G →* Completion F) :
    ∃! k : B →* Completion F, k.comp j = f := by
  let g (i : ℕ) := (proj F i).comp f
  let l (i : ℕ) := QuotientGroup.lift (lowerCentral G i) (g i)
    (lowerCentral_le_ker _ (nil_stage _ _))
  let v (i : ℕ) := (l i).comp (Orr.inverse h i).toMonoidHom
  have he (a : G) (i : ℕ) : v i (quot B i (j a)) = proj F i (f a) := by
    change l i (Orr.inverse h i (quot B i (j a))) = _
    rw [← onStage_quot]
    exact congrArg (l i) ((MulEquiv.ofBijective _ (h i)).symm_apply_apply (quot G i a))
  have hs := Orr.stage_full h
  obtain ⟨k,hk,_⟩ := Pro.universal (fun i => (v i).comp (quot B i)) (by
    intro i m hi x
    have hu : (down F hi).comp ((v m).comp (quot B m)) = (v i).comp (quot B i) := by
      apply hs.nil_ext _ (nil_stage _ _)
      intro a
      simp only [MonoidHom.comp_apply,he,down_proj]
    exact DFunLike.congr_fun hu x)
  have he' : k.comp j = f :=
    MonoidHom.ext fun a => coord_ext fun i => (hk i (j a)).trans (he a i)
  refine ⟨k,he',?_⟩
  intro u hu
  apply MonoidHom.ext
  intro x
  apply coord_ext
  intro i
  have heq : (proj F i).comp u = (proj F i).comp k := by
    apply hs.nil_ext _ (nil_stage _ _)
    intro a
    exact congrArg (proj F i) ((DFunLike.congr_fun hu a).trans
      (DFunLike.congr_fun he' a).symm)
  exact DFunLike.congr_fun heq x

theorem local_group [Group.FG B] (h : Orr.Stages j) (hn : NormalBasis j)
    {K : Subgroup (Completion F)} (hk : Stable .algebraic K) (f : G →* K) :
    ∃! k : B →* K, k.comp j = f := by
  obtain ⟨v,hv,_⟩ := extend_completion h (K.subtype.comp f)
  have he (a) : v (j a) ∈ K := (DFunLike.congr_fun hv a).symm ▸ (f a).property
  let k := v.codRestrict K (hk.normal_generators hn he)
  have hkj : k.comp j = f := MonoidHom.ext fun a => Subtype.ext (DFunLike.congr_fun hv a)
  refine ⟨k,hkj,fun z hz => ?_⟩
  exact Closed.normal_ext hn (hk.closed (closed_completion _ _)) (fun a =>
    (DFunLike.congr_fun hz a).trans (DFunLike.congr_fun hkj a).symm)

theorem target [Group.FG B] (h : Orr.Stages j) (hn : NormalBasis j)
    (f : G →* model .algebraic F) :
    ∃! k : B →* model .algebraic F, k.comp j = f :=
  local_group h hn (hull_stable _ _) f

end Parafree.Pro.Homology.Revised.Vogel

end
