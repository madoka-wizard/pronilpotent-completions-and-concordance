module

public import Parafree.SplitHNN
public import Parafree.LocalHyperbolic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Lean.Elab.Tactic.Omega

/-!
# A free basis adapted to the first associated subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

abbrev X := IsFreeGroup.Generators P.A ⊕ ↥P.comp.S

instance finiteX : Finite P.X := by
  let _ := (Group.fg_iff_subgroup_fg P.A).mpr P.fgA
  let _ := finite_free_generators P.A
  let _ := P.comp.finite.to_subtype
  unfold X
  infer_instance

def name : P.X → P.B :=
  Sum.elim (fun x => (IsFreeGroup.of x : P.A).val) Subtype.val

def decode : FreeGroup P.X →* P.B := FreeGroup.lift P.name

def leftBasis : P.A →* FreeGroup P.X :=
  (FreeGroup.map Sum.inl).comp (IsFreeGroup.toFreeGroup P.A).toMonoidHom

theorem left_of (a : IsFreeGroup.Generators P.A) :
    P.leftBasis (IsFreeGroup.of a) = FreeGroup.of (Sum.inl a) := by
  change FreeGroup.map (Sum.inl : _ → P.X)
    ((IsFreeGroup.mulEquiv P.A).symm ((IsFreeGroup.mulEquiv P.A) (FreeGroup.of a))) = _
  rw [MulEquiv.symm_apply_apply,FreeGroup.map.of]

theorem decode_left (a : P.A) : P.decode (P.leftBasis a) = a.val := by
  have he : P.decode.comp P.leftBasis = P.A.subtype := by
    apply IsFreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,P.left_of,decode,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he a

theorem encoding_exists :
    ∃ k : P.B →* FreeGroup P.X, (∀ a : P.A, k a.val = P.leftBasis a) ∧
      (∀ s : P.comp.S, k s.val = FreeGroup.of (Sum.inr s)) :=
  P.comp.extend _ P.leftBasis (fun s => FreeGroup.of (Sum.inr s))

def encode := P.encoding_exists.choose

theorem encode_left (a : P.A) : P.encode a.val = P.leftBasis a :=
  P.encoding_exists.choose_spec.1 a

theorem encode_right (a : P.comp.S) : P.encode a.val = FreeGroup.of (Sum.inr a) :=
  P.encoding_exists.choose_spec.2 a

theorem encode_name (x : P.X) : P.encode (P.name x) = FreeGroup.of x := by
  cases x with
  | inl a => exact (P.encode_left _).trans (P.left_of a)
  | inr s => exact P.encode_right s

theorem encode_decode (x : FreeGroup P.X) : P.encode (P.decode x) = x := by
  have he : P.encode.comp P.decode = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply,decode,FreeGroup.lift_apply_of,P.encode_name]
    rfl
  exact DFunLike.congr_fun he x

theorem decode_encode (x : P.B) : P.decode (P.encode x) = x := by
  let J : Subgroup P.B :=
    { carrier := {y | P.decode (P.encode y) = y}
      one_mem' := by change P.decode (P.encode 1) = 1; rw [map_one,map_one]
      mul_mem' := by
        intro a b ha hb
        change P.decode (P.encode (a*b)) = a*b
        rw [map_mul,map_mul,show P.decode (P.encode a) = a from ha,
          show P.decode (P.encode b) = b from hb]
      inv_mem' := by
        intro a ha
        change P.decode (P.encode a⁻¹) = a⁻¹
        rw [map_inv,map_inv,show P.decode (P.encode a) = a from ha] }
  have hJ : J = ⊤ := by
    apply P.comp.generate
    · intro a ha
      change P.decode (P.encode (⟨a,ha⟩ : P.A).val) = a
      rw [P.encode_left,P.decode_left]
    intro a ha
    change P.decode (P.encode (P.name (.inr ⟨a,ha⟩))) = a
    rw [P.encode_name,decode,FreeGroup.lift_apply_of]
    rfl
  exact show x ∈ J from hJ.symm ▸ Subgroup.mem_top x

end Parafree.Coherence.SplitHNN

end

/-!
## Reduced words in the adapted basis
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

abbrev Ltr := P.X × Bool
abbrev Tape := List P.Ltr

def read (l : P.Tape) : P.B := P.decode (FreeGroup.mk l)
def word (x : P.B) : P.Tape := (P.encode x).toWord
def len (x : P.B) : ℕ := (P.word x).length

theorem read_nil : P.read [] = 1 := P.decode.map_one

theorem read_append (l m : P.Tape) :
    P.read (l ++ m) = P.read l * P.read m := P.decode.map_mul (FreeGroup.mk l) (FreeGroup.mk m)

theorem read_rev (l : P.Tape) :
    P.read (FreeGroup.invRev l) = (P.read l)⁻¹ := P.decode.map_inv (FreeGroup.mk l)

theorem read_word (x : P.B) : P.read (P.word x) = x := by
  rw [read,word,FreeGroup.mk_toWord,P.decode_encode]

theorem reduced (x : P.B) : FreeGroup.IsReduced (P.word x) :=
  FreeGroup.isReduced_toWord

theorem word_read (l : P.Tape) (h : FreeGroup.IsReduced l) : P.word (P.read l) = l := by
  rw [word,read,P.encode_decode,FreeGroup.toWord_mk,h.reduce_eq]

theorem len_read_le (l : P.Tape) : P.len (P.read l) ≤ l.length := by
  rw [len,word,read,P.encode_decode]
  exact FreeGroup.norm_mk_le

theorem len_one : P.len 1 = 0 := by
  rw [len,word,map_one,FreeGroup.toWord_one]
  rfl

theorem len_inv (x : P.B) : P.len x⁻¹ = P.len x := by
  rw [len,len,word,map_inv,FreeGroup.toWord_inv,FreeGroup.invRev_length]
  rfl

theorem len_mul (x y : P.B) : P.len (x*y) ≤ P.len x + P.len y := by
  rw [len,word,map_mul]
  exact FreeGroup.norm_mul_le _ _

theorem word_inv (x : P.B) : P.word x⁻¹ = FreeGroup.invRev (P.word x) := by
  rw [word,map_inv,FreeGroup.toWord_inv]
  rfl

def pureA (l : P.Tape) : Prop := ∀ c ∈ l, P.read [c] ∈ P.A

theorem pure_sub {l m : P.Tape} (hl : P.pureA l) (hm : m.Sublist l) : P.pureA m :=
  fun c hc => hl c (hm.subset hc)

theorem read_pure {l : P.Tape} (hl : P.pureA l) : P.read l ∈ P.A := by
  induction l with
  | nil => rw [P.read_nil]; exact P.A.one_mem
  | cons c t ih =>
    rw [show c :: t = [c] ++ t from rfl,P.read_append]
    exact P.A.mul_mem (hl c List.mem_cons_self) (ih (P.pure_sub hl (List.sublist_cons_self _ _)))

theorem pure_word (a : P.A) : P.pureA (P.word a.val) := by
  rw [word,P.encode_left,leftBasis,MonoidHom.comp_apply]
  generalize (IsFreeGroup.toFreeGroup P.A).toMonoidHom a = w
  rw [← FreeGroup.mk_toWord (x := w),FreeGroup.map.mk,FreeGroup.toWord_mk]
  apply P.pure_sub _ FreeGroup.reduce.red.sublist
  intro c hc
  obtain ⟨⟨x,b⟩,_,rfl⟩ := List.mem_map.mp hc
  cases b
  · have h : P.read [(Sum.inl x,true)] ∈ P.A := by
      change P.decode (FreeGroup.of (Sum.inl x)) ∈ P.A
      rw [decode,FreeGroup.lift_apply_of]
      exact (IsFreeGroup.of x : P.A).property
    change P.read (FreeGroup.invRev [(Sum.inl x,true)]) ∈ P.A
    rw [P.read_rev]
    exact P.A.inv_mem h
  change P.decode (FreeGroup.of (Sum.inl x)) ∈ P.A
  rw [decode,FreeGroup.lift_apply_of]
  exact (IsFreeGroup.of x : P.A).property

theorem pure_rev {l : P.Tape} (hl : P.pureA l) : P.pureA (FreeGroup.invRev l) := by
  intro c hc
  rw [FreeGroup.invRev,List.mem_reverse] at hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  change P.read (FreeGroup.invRev [x]) ∈ P.A
  rw [P.read_rev]
  exact P.A.inv_mem (hl x hx)

end Parafree.Coherence.SplitHNN

end

/-!
## A finite list of cosets suffices for all reduced prefixes
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

def Fence (T : Set P.B) (w : P.Tape) : Prop :=
  ∀ p q : P.Tape, p ++ q = w → ∃ t ∈ T, P.read p * t⁻¹ ∈ P.β.range

variable {P} {T : Set P.B} {l m : P.Tape}

theorem Fence.red (h : P.Fence T l) (hr : FreeGroup.Red l m) : P.Fence T m := by
  intro p q e
  subst m
  obtain ⟨v,w,hvw,hv,_⟩ := FreeGroup.Red.to_append_iff.mp hr
  have he : P.read v = P.read p :=
    congrArg P.decode (FreeGroup.reduce.exact (FreeGroup.reduce.eq_of_red hv))
  rw [← he]
  exact h v w hvw.symm

theorem Fence.append (hl : P.Fence T l) (hm : P.Fence T m) (h : P.read l ∈ P.β.range) :
    P.Fence T (l ++ m) := by
  intro p q e
  rcases List.append_eq_append_iff.mp e with ⟨r,er,_⟩ | ⟨r,er,hr⟩
  · exact hl p r er.symm
  obtain ⟨t,ht,ht'⟩ := hm r q hr.symm
  refine ⟨t,ht,?_⟩
  rw [er,P.read_append,mul_assoc]
  exact P.β.range.mul_mem h ht'

theorem Fence.inverse (hl : P.Fence T l) (h : P.read l ∈ P.β.range) :
    P.Fence T (FreeGroup.invRev l) := by
  intro p q e
  have he : FreeGroup.invRev q ++ FreeGroup.invRev p = l := by
    rw [← FreeGroup.invRev_append,e,FreeGroup.invRev_invRev]
  obtain ⟨t,ht,ht'⟩ := hl _ _ he
  refine ⟨t,ht,?_⟩
  have hs := P.β.range.mul_mem (P.β.range.inv_mem h) ht'
  have hval : P.read l = P.read (FreeGroup.invRev q) * (P.read p)⁻¹ := by
    rw [← he,P.read_append,P.read_rev p]
  rw [hval] at hs
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using hs

theorem Fence.mul {x y : P.B} (hx : P.Fence T (P.word x)) (hy : P.Fence T (P.word y))
    (h : x ∈ P.β.range) : P.Fence T (P.word (x*y)) := by
  apply (hx.append hy (by rwa [P.read_word])).red
  rw [word,word,word,map_mul,FreeGroup.toWord_mul]
  exact FreeGroup.reduce.red

theorem fence_exists (P : SplitHNN G) :
    ∃ T : Set P.B, T.Finite ∧ ∀ x ∈ P.β.range, P.Fence T (P.word x) := by
  let _ := (Group.fg_iff_subgroup_fg P.A).mpr P.fgA
  have hf := (Group.fg_iff_subgroup_fg _).mp (Group.fg_range P.β)
  obtain ⟨S,hS,hfin⟩ := (Subgroup.fg_iff _).mp hf
  let pre (x : P.B) (i : Fin ((P.word x).length + 1)) := P.read ((P.word x).take i.val)
  let T := insert (1 : P.B) (⋃ x ∈ S, Set.range (pre x))
  have ht : T.Finite := (hfin.biUnion (fun x _ => Set.finite_range (pre x))).insert _
  refine ⟨T,ht,?_⟩
  intro x hx
  rw [← hS] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    intro p q hp
    refine ⟨P.read p,Or.inr ?_,?_⟩
    · refine Set.mem_biUnion hy ⟨⟨p.length,?_⟩,?_⟩
      · rw [← hp,List.length_append]; omega
      change P.read ((P.word y).take p.length) = P.read p
      rw [← hp,List.take_left]
    rw [mul_inv_cancel]
    exact P.β.range.one_mem
  | one =>
    intro p q hp
    rw [word,map_one,FreeGroup.toWord_one,List.append_eq_nil_iff] at hp
    refine ⟨1,Set.mem_insert _ _,?_⟩
    rw [hp.1,P.read_nil,inv_one,mul_one]
    exact P.β.range.one_mem
  | mul x y hx _ ih jh => exact ih.mul jh (hS ▸ hx)
  | inv x hx ih =>
    rw [P.word_inv]
    exact ih.inverse (by rw [P.read_word]; exact hS ▸ hx)

end Parafree.Coherence.SplitHNN

end

/-!
## Bounded penetration of the other associated subgroup
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

theorem coset_unique (a x y t : P.B) (hx : x ∈ P.A) (hy : y ∈ P.A)
    (h₁ : a * x * t⁻¹ ∈ P.β.range) (h₂ : a * y * t⁻¹ ∈ P.β.range) : x = y := by
  obtain ⟨v,hv⟩ := P.β.range.mul_mem h₁ (P.β.range.inv_mem h₂)
  have he : a⁻¹ * P.β v * (a⁻¹)⁻¹ = x * y⁻¹ := by
    rw [hv]
    simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  have hv' := P.separated a⁻¹ v (he.symm ▸ P.A.mul_mem hx (P.A.inv_mem hy))
  rw [hv',map_one,mul_one,mul_inv_cancel] at he
  exact mul_inv_eq_one.mp he.symm

def Penetration (C : ℕ) : Prop :=
  ∀ y ∈ P.β.range, ∀ l : P.Tape, l.IsInfix (P.word y) → P.pureA l → l.length ≤ C

theorem penetration : ∃ C : ℕ, P.Penetration C := by
  obtain ⟨T,ht,hT⟩ := P.fence_exists
  let _ := ht.to_subtype
  refine ⟨Nat.card T,?_⟩
  intro y hy l hl hp
  obtain ⟨a,b,hab⟩ := hl
  have hh (i : Fin l.length) :
      ∃ t : T, P.read a * P.read (l.take i.val) * t.val⁻¹ ∈ P.β.range := by
    have e : (a ++ l.take i.val) ++ (l.drop i.val ++ b) = P.word y := by
      rw [← hab,List.append_assoc,List.append_assoc,← List.append_assoc (l.take _),
        List.take_append_drop]
    obtain ⟨t,htt,h⟩ := hT y hy _ _ e
    rw [P.read_append] at h
    exact ⟨⟨t,htt⟩,h⟩
  choose f hf using hh
  have hr := (P.reduced y).infix (show l.IsInfix (P.word y) from ⟨a,b,hab⟩)
  have hr' (i : Fin l.length) : P.len (P.read (l.take i.val)) = i.val := by
    have hi : (l.take i.val).IsInfix l := ⟨[],l.drop i.val,List.take_append_drop _ _⟩
    rw [len,P.word_read _ (hr.infix hi),List.length_take,min_eq_left i.isLt.le]
  have hi : Function.Injective f := by
    intro i j e
    have hx (k : Fin l.length) := P.read_pure (P.pure_sub hp (List.take_sublist k.val l))
    have h := P.coset_unique _ _ _ _ (hx i) (hx j) (hf i) (by rw [e]; exact hf j)
    exact Fin.ext ((hr' i).symm.trans ((congrArg P.len h).trans (hr' j)))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

end Parafree.Coherence.SplitHNN

end
