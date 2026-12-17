module

public import Parafree.HmlDeltaMarked
public import Parafree.HmlDeltaSequence
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Invariant subsets of a permutation basis and the active centralizers
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

structure Part (G X : Type) [Group G] [MulAction G X] where
  mem : X → Prop
  stable : ∀ (g : G) x, mem x → mem (g • x)

namespace Part

variable (B : Part G X)

abbrev Basis := {x : X // B.mem x}

theorem mem_smul (g : G) (x : X) : B.mem (g • x) ↔ B.mem x :=
  ⟨fun h => by simpa using B.stable g⁻¹ _ h,B.stable _ _⟩

instance : MulAction G B.Basis where
  smul g x := ⟨g • x.val,B.stable g _ x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

def rest : Part G X := ⟨fun x => ¬ B.mem x,fun g x => mt (B.mem_smul g x).mp⟩

theorem stab (x : B.Basis) : stabilizer G x = stabilizer G x.val := by
  apply SetLike.ext
  intro g
  rw [mem_stabilizer_iff,mem_stabilizer_iff]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end Part

section

variable (e : G →* F)

abbrev Ambient (_e : G →* F) := Space F

instance restricted : MulAction G (Ambient e) := MulAction.compHom (Space F) e

def live : Part G (Ambient e) where
  mem x := match x with
    | .inl C => ¬ IsCyclic (C.group.comap e)
    | .inr _ => True
  stable g x hx := by
    cases x with
    | inl C => exact pull_move_noncyclic (C := C) (e := e) g hx
    | inr _ => exact True.intro

instance : Nonempty (live e).Basis := ⟨⟨Sum.inr 1,True.intro⟩⟩

def markedPoint (C : Active e) : (live e).Basis := ⟨Sum.inl C.val,C.property⟩

theorem markedPoint_inj : Function.Injective (markedPoint e) :=
  fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg (fun x : (live e).Basis => x.val) h))

theorem live_marked (h : Rigid F) (hG : Rigid G) (he : Function.Injective e) :
    Nonempty (Marked G (live e).Basis) := by
  obtain ⟨b,hb,hm⟩ := formula16 h hG he
  refine ⟨⟨(markedPoint e) ∘ b.symm,(markedPoint_inj e).comp b.symm.injective,?_,?_⟩⟩
  · intro g a
    have hu : b.symm (g • a) = g • b.symm a := by
      apply b.injective
      rw [hm,b.apply_symm_apply,b.apply_symm_apply]
    rw [Function.comp_apply,hu]
    rfl
  · rintro ⟨C,hC⟩ hx g hg
    cases C with
    | inl C =>
      let a : Active e := ⟨C,hC⟩
      exact False.elim (hx ⟨b a,by rw [Function.comp_apply,b.symm_apply_apply];rfl⟩)
    | inr x =>
      have he' := (free_fixed_iff x (e g)).mp (congrArg Subtype.val hg)
      exact he (he'.trans (map_one _).symm)

theorem rest_cyclic (h : Rigid F) (x : (live e).rest.Basis) : IsCyclic (stabilizer G x) := by
  rw [(live e).rest.stab x]
  rcases x with ⟨x,hx⟩
  cases x with
  | inl C =>
    have he : @stabilizer G (Ambient e) _ (restricted e) (Sum.inl C) = C.group.comap e := by
      apply SetLike.ext
      exact fun g => mem_stabilizer_iff.trans (point_fixed_iff h C (e g))
    rw [he]
    exact not_not.mp hx
  | inr x => exact False.elim (hx True.intro)

end

end Parafree.Adic.Delta

end

/-!
## Inclusion and projection for an invariant subset
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

variable {G X Y : Type} [Group G] [MulAction G X]

open scoped Classical

variable (B : Part G X)

def inc : ℤ[B.Basis] →ₗ[ℤ] ℤ[X] := eval fun x : B.Basis => pt x.val

theorem inc_pt (x : B.Basis) : inc B (pt x) = pt x.val := eval_pt _ _

def split (x : X) : ℤ[B.Basis] :=
  if h : B.mem x then pt ⟨x,h⟩ else 0

def cut : ℤ[X] →ₗ[ℤ] ℤ[B.Basis] := eval (split B)

theorem cut_pt (x : X) : cut B (pt x) = split B x := eval_pt _ _

theorem cut_inc (v : ℤ[B.Basis]) : cut B (inc B v) = v := by
  refine pt_span (P := fun x => cut B (inc B x) = x) ?_ ?_ ?_ ?_ v
  · simp
  · intro x
    rw [inc_pt,cut_pt]
    exact dif_pos x.property
  · intro a b ha hb;rw [map_add,map_add,ha,hb]
  · intro r a ha;rw [map_smul,map_smul,ha]

theorem cut_rest_inc (v : ℤ[B.Basis]) : cut B.rest (inc B v) = 0 := by
  refine pt_span (P := fun x => cut B.rest (inc B x) = 0) ?_ ?_ ?_ ?_ v
  · simp
  · intro x
    rw [inc_pt,cut_pt]
    exact dif_neg (fun h => h x.property)
  · intro a b ha hb;rw [map_add,map_add,ha,hb,add_zero]
  · intro r a ha;rw [map_smul,map_smul,ha,smul_zero]

theorem partition (v : ℤ[X]) : inc B (cut B v) + inc B.rest (cut B.rest v) = v := by
  refine pt_span (P := fun x => inc B (cut B x) + inc B.rest (cut B.rest x) = x)
    ?_ ?_ ?_ ?_ v
  · simp
  · intro x
    rw [cut_pt,cut_pt,split,split]
    by_cases h : B.mem x
    · have h' : ¬ B.rest.mem x := fun ht => ht h
      rw [dif_pos h,dif_neg h',map_zero,add_zero,inc_pt]
    · have h' : B.rest.mem x := h
      rw [dif_neg h,dif_pos h',map_zero,zero_add,inc_pt]
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,ha,hb]
  · intro r a ha
    rw [map_smul,map_smul,map_smul,map_smul,← smul_add,ha]

theorem sum_inc (v : ℤ[B.Basis]) : sum X (inc B v) = sum B.Basis v := by
  refine pt_span (P := fun x => sum X (inc B x) = sum B.Basis x) ?_ ?_ ?_ ?_ v
  · simp
  · intro x;rw [inc_pt,sum_pt,sum_pt]
  · intro a b ha hb;rw [map_add,map_add,map_add,ha,hb]
  · intro r a ha;rw [map_smul,map_smul,map_smul,ha]

theorem inc_equivariant (g : G) (v : ℤ[B.Basis]) :
    inc B (Representation.ofMulAction ℤ G B.Basis g v) =
      Representation.ofMulAction ℤ G X g (inc B v) := by
  refine pt_span (P := fun x => inc B (Representation.ofMulAction ℤ G B.Basis g x) =
    Representation.ofMulAction ℤ G X g (inc B x)) ?_ ?_ ?_ ?_ v
  · simp
  · intro x
    rw [inc_pt,pt,pt,Representation.ofMulAction_single,Representation.ofMulAction_single]
    exact inc_pt _ (g • x)
  · intro a b ha hb;rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro r a ha;rw [map_smul,map_smul,map_smul,map_smul,ha]

theorem cut_equivariant (g : G) (v : ℤ[X]) :
    cut B (Representation.ofMulAction ℤ G X g v) =
      Representation.ofMulAction ℤ G B.Basis g (cut B v) := by
  refine pt_span (P := fun x => cut B (Representation.ofMulAction ℤ G X g x) =
    Representation.ofMulAction ℤ G B.Basis g (cut B x)) ?_ ?_ ?_ ?_ v
  · simp
  · intro x
    have hm : Representation.ofMulAction ℤ G X g (pt x) = pt (g • x) :=
      Representation.ofMulAction_single _ _ _
    rw [hm,cut_pt,cut_pt,split,split]
    by_cases h : B.mem x
    · rw [dif_pos (B.stable _ _ h),dif_pos h]
      exact (Representation.ofMulAction_single g (⟨x,h⟩ : B.Basis) 1).symm
    rw [dif_neg (mt (B.mem_smul _ _).mp h),dif_neg h,map_zero]
  · intro a b ha hb;rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro r a ha;rw [map_smul,map_smul,map_smul,map_smul,ha]

end Parafree.Adic.Delta

end

/-!
## The quotient of two augmentation modules
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

variable {G X Y : Type} [Group G] [MulAction G X]

variable (B : Part G X)

def embed : D G B.Basis ⟶ D G X := Rep.ofHom
  ⟨LinearMap.codRestrict (kernel X) ((inc B).comp (kernel B.Basis).subtype) (fun v =>
    (sum_inc B v.val).trans v.property),
    fun g => LinearMap.ext (fun v => Subtype.ext (inc_equivariant B g v.val))⟩

def quotient : D G X ⟶ Rep.ofMulAction ℤ G B.rest.Basis := Rep.ofHom
  ⟨(cut B.rest).comp (kernel X).subtype,
    fun g => LinearMap.ext (fun v => cut_equivariant B.rest g v.val)⟩

def partialSequence : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (embed B) (quotient B) (by
    ext x y
    exact congrArg (fun u : ℤ[B.rest.Basis] => u.coeff y) (cut_rest_inc B x.val))

theorem part_exact [Nonempty B.Basis] : (partialSequence B).ShortExact := by
  refine { exact := (Pro.Dimension.exact_at _).mpr ?_
           mono_f := (Rep.mono_iff_injective _).mpr ?_
           epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · intro y
    change cut B.rest y.val = 0 ↔ ∃ z : D G B.Basis, (embed B).hom z = y
    constructor
    · intro hy
      have he := partition B y.val
      rw [hy,map_zero,add_zero] at he
      have hz : sum B.Basis (cut B y.val) = 0 := by
        rw [← sum_inc B,he]
        exact y.property
      exact ⟨⟨cut B y.val,hz⟩,Subtype.ext he⟩
    · rintro ⟨z,rfl⟩
      exact cut_rest_inc B z.val
  · intro v w h
    exact Subtype.ext ((cut_inc B v.val).symm.trans ((congrArg (cut B)
      (congrArg Subtype.val h)).trans (cut_inc B w.val)))
  · change Function.Surjective (fun z : kernel X => cut B.rest z.val)
    intro v
    let x := Classical.arbitrary B.Basis
    let y := inc B.rest v - inc B (sum B.rest.Basis v • pt x)
    have hy : sum X y = 0 := by
      unfold y
      rw [map_sub,sum_inc,sum_inc,map_smul,sum_pt,smul_eq_mul,mul_one,sub_self]
    refine ⟨⟨y,hy⟩,?_⟩
    change cut B.rest y = v
    unfold y
    rw [map_sub,cut_inc,cut_rest_inc,sub_zero]

theorem from_part [Nonempty B.Basis] (h : HasProjectiveDimensionLT (D G B.Basis) 2)
    (hr : HasProjectiveDimensionLT (Rep.ofMulAction ℤ G B.rest.Basis) 2) :
    HasProjectiveDimensionLT (D G X) 2 :=
  (part_exact B).hasProjectiveDimensionLT_X₂ 2 h hr

end Parafree.Adic.Delta

end
