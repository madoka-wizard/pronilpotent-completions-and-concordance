module

public import Parafree.BoundedFragments
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.Algebra.Group.Conj
import Lean.Elab.Tactic.Omega

/-!
# The finite alphabet of the HNN presentation
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

abbrev Letter := Option P.X
abbrev Input := FreeGroup P.Letter

def base : P.B →* P.Input := (FreeGroup.map some).comp P.encode
def stable : P.Input := FreeGroup.of none

def eval : P.Input →* G :=
  FreeGroup.lift fun x => match x with
    | none => P.t
    | some a => P.i (P.name a)

theorem base_name (x : P.X) : P.base (P.name x) = FreeGroup.of (some x) := by
  rw [base,MonoidHom.comp_apply,P.encode_name,FreeGroup.map.of]

theorem eval_stable : P.eval P.stable = P.t := by
  rw [eval,stable,FreeGroup.lift_apply_of]

theorem eval_base (x : P.B) : P.eval (P.base x) = P.i x := by
  have he : P.eval.comp (FreeGroup.map some) = P.i.comp P.decode := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply,FreeGroup.map.of,eval,FreeGroup.lift_apply_of,
      MonoidHom.comp_apply,decode,FreeGroup.lift_apply_of]
  rw [base,MonoidHom.comp_apply,← MonoidHom.comp_apply,he,MonoidHom.comp_apply,P.decode_encode]

theorem eval_surj : Function.Surjective P.eval := by
  rw [← MonoidHom.range_eq_top]
  exact P.gen _ ⟨P.stable,P.eval_stable⟩ (fun b => ⟨P.base b,P.eval_base b⟩)

theorem len_name (x : P.X) : P.len (P.name x) = 1 := by
  rw [len,word,P.encode_name,FreeGroup.toWord_of]
  rfl

def relator (a : P.A) : P.Input :=
  P.stable * P.base a.val * P.stable⁻¹ * (P.base (P.β a))⁻¹

def rels : Set P.Input :=
  Set.range fun c : {l : P.Ltr // P.read [l] ∈ P.A} => P.relator ⟨P.read [c.val],c.property⟩

theorem finite_rels : P.rels.Finite := Set.finite_range _

theorem valid_rels : P.rels ⊆ (P.eval.ker : Set P.Input) := by
  rintro _ ⟨c,rfl⟩
  apply MonoidHom.mem_ker.mpr
  simp only [relator,map_mul,map_inv,P.eval_stable,P.eval_base]
  rw [← P.rel,mul_inv_cancel]

def Close (w v : P.Input) (n : ℕ) : Prop := Fills P.rels (w*v⁻¹) n

variable {P} {a b c d : P.Input} {n m : ℕ}

theorem Close.refl (a : P.Input) : P.Close a a 0 := by
  rw [Close,mul_inv_cancel]
  exact .empty

theorem Close.trans (h : P.Close a b n) (k : P.Close b c m) : P.Close a c (n+m) :=
  Fills.trans h k

theorem Close.symm (h : P.Close a b n) : P.Close b a n := by
  simpa only [Close,mul_inv_rev,inv_inv] using (Fills.inv h)

theorem Close.conj (h : P.Close a b n) (x : P.Input) :
    P.Close (x*a*x⁻¹) (x*b*x⁻¹) n := Fills.right _ (Fills.left _ h)

theorem Close.mul (h : P.Close a b n) (k : P.Close c d m) : P.Close (a*c) (b*d) (n+m) :=
  Fills.trans (Fills.right c h) (Fills.left b k)

end Parafree.Coherence.SplitHNN

end

/-!
## One cell per letter on the free factor side of a corridor
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

theorem close_single (x : P.Ltr) (h : P.read [x] ∈ P.A) :
    P.Close (P.stable * P.base (P.read [x]) * P.stable⁻¹)
      (P.base (P.β ⟨P.read [x],h⟩)) 1 :=
  .cell (show P.relator ⟨_,h⟩ ∈ P.rels from ⟨⟨x,h⟩,rfl⟩)

theorem close_append (x y : P.A) {n m : ℕ}
    (hx : P.Close (P.stable * P.base x.val * P.stable⁻¹) (P.base (P.β x)) n)
    (hy : P.Close (P.stable * P.base y.val * P.stable⁻¹) (P.base (P.β y)) m) :
    P.Close (P.stable * P.base (x*y).val * P.stable⁻¹) (P.base (P.β (x*y))) (n+m) := by
  simpa only [Subgroup.coe_mul,map_mul,mul_assoc,inv_mul_cancel_left] using hx.mul hy

theorem close_list (l : P.Tape) (hl : P.pureA l) :
    ∀ a : P.A, a.val = P.read l →
      P.Close (P.stable * P.base a.val * P.stable⁻¹) (P.base (P.β a)) l.length := by
  induction l with
  | nil =>
    intro a ha
    have e : a = 1 := Subtype.ext (ha.trans P.read_nil)
    rw [e,Subgroup.coe_one,map_one,mul_one,mul_inv_cancel,map_one,map_one]
    exact Close.refl _
  | cons c t ih =>
    intro a ha
    have ht := P.pure_sub hl (List.sublist_cons_self _ _)
    let x : P.A := ⟨P.read [c],hl c List.mem_cons_self⟩
    let y : P.A := ⟨P.read t,P.read_pure ht⟩
    have e : a = x*y := Subtype.ext (ha.trans (P.read_append [c] t))
    rw [e,List.length_cons,Nat.add_comm]
    exact P.close_append x y (P.close_single c _) (ih ht y rfl)

theorem close_pos (a : P.A) :
    P.Close (P.stable * P.base a.val * P.stable⁻¹) (P.base (P.β a)) (P.len a.val) :=
  P.close_list _ (P.pure_word a) a (P.read_word _).symm

theorem close_neg (a : P.A) :
    P.Close (P.stable⁻¹ * P.base (P.β a) * P.stable) (P.base a.val) (P.len a.val) := by
  simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using
    (P.close_pos a).symm.conj P.stable⁻¹

end Parafree.Coherence.SplitHNN

end

/-!
## Partial diagrams over the separated HNN presentation
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

/-- A noncrossing system of corridors reduces an input spelling to a base value.
The last two indices count the original letters and cells, respectively. -/
inductive Span : P.Input → P.B → ℕ → ℕ → Prop
  | nil : Span 1 1 0 0
  | atom (x : P.B) (hx : P.len x ≤ 1) : Span (P.base x) x 1 0
  | mul {u v : P.Input} {x y : P.B} {n m k j : ℕ} :
      Span u x n k → Span v y m j → Span (u*v) (x*y) (n+m) (k+j)
  | up (a : P.A) {w : P.Input} {n k : ℕ} :
      Span w a.val n k → Span (P.stable*w*P.stable⁻¹) (P.β a) (n+2) (k+P.len a.val)
  | down (a : P.A) {w : P.Input} {n k : ℕ} :
      Span w (P.β a) n k → Span (P.stable⁻¹*w*P.stable) a.val (n+2) (k+P.len a.val)

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

theorem Span.close (h : P.Span w x n k) : P.Close w (P.base x) k := by
  induction h with
  | nil => rw [map_one]; exact Close.refl _
  | atom => exact Close.refl _
  | mul _ _ i j => rw [map_mul]; exact i.mul j
  | up a _ i => exact (i.conj _).trans (P.close_pos a)
  | down a _ i =>
    have h := i.conj P.stable⁻¹
    rw [inv_inv] at h
    exact h.trans (P.close_neg a)

theorem Span.sound (h : P.Span w x n k) : P.eval w = P.i x := by
  have hw := (Fills.mem h.close)
  have he := Subgroup.normalClosure_le_normal P.valid_rels hw
  rw [MonoidHom.mem_ker,map_mul,map_inv,P.eval_base] at he
  exact mul_inv_eq_one.mp he

theorem Span.fills (h : P.Span w 1 n k) : Fills P.rels w k := by
  simpa only [Close,map_one,inv_one,mul_one] using h.close

def tick (P : SplitHNN G) (s : Bool) : P.Input :=
  if s then P.stable else P.stable⁻¹

def dir (s : Bool) : ℤˣ := if s then 1 else -1

end Parafree.Coherence.SplitHNN

end

/-!
## Prepending one stable letter to a Britton-reduced expression
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

def Chain (l : List (ℤˣ × P.B)) : Prop :=
  l.IsChain (fun a b => a.2 ∈ HNNExtension.toSubgroup P.A P.β.range a.1 → a.1 = b.1)

inductive Parse : P.Input → ℕ → P.B → List (ℤˣ × P.B) → Prop
  | nil {w : P.Input} {x : P.B} {n k : ℕ} :
      P.Span w x n k → Parse w n x []
  | cons (s : Bool) {u v : P.Input} {x y : P.B} {n k m : ℕ}
      {l : List (ℤˣ × P.B)} : P.Span u x n k → Parse v m y l →
      Parse (u * (P.tick s * v)) (n+1+m) x ((dir s,y)::l)

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

variable {l : List (ℤˣ × P.B)}

theorem Parse.left (h : P.Parse w n x l) (hv : P.Span v y m j) :
    P.Parse (v*w) (m+n) (y*x) l := by
  cases h with
  | nil h => exact .nil (hv.mul h)
  | cons s h p =>
    rw [← mul_assoc,← Nat.add_assoc,← Nat.add_assoc]
    exact .cons s (hv.mul h) p

theorem Parse.tick (h : P.Parse w n x l) (hc : P.Chain l) (s : Bool) :
    ∃ y r, P.Parse (P.tick s * w) (n+1) y r ∧ P.Chain r := by
  by_cases he : P.Chain ((dir s,x)::l)
  · refine ⟨1,_,?_,he⟩
    simpa only [one_mul,zero_add,Nat.add_comm 1] using Parse.cons s Span.nil h
  cases h with
  | nil => exact False.elim (he (by simp [Chain]))
  | @cons q a b x y n k m l ha hb =>
    have hp : x ∈ HNNExtension.toSubgroup P.A P.β.range (dir s) ∧ dir s ≠ dir q := by
      by_contra hn
      apply he
      apply List.isChain_cons_cons.mpr
      refine ⟨fun h => ?_,hc⟩
      exact of_not_not fun hne => hn ⟨h,hne⟩
    have hc' : P.Chain l := List.IsChain.tail hc
    have ne : s ≠ q := fun e => hp.2 (congrArg _ e)
    cases s <;> cases q
    · exact False.elim (ne rfl)
    · have hβ : x ∈ P.β.range := hp.1
      obtain ⟨u,hu⟩ := hβ
      subst x
      refine ⟨u.val*y,l,?_,hc'⟩
      rw [show n+1+m+1=n+2+m by omega]
      simpa only [tick,if_true,Bool.false_eq_true,if_false,mul_assoc] using
        hb.left (Span.down u ha)
    · let u : P.A := ⟨x,hp.1⟩
      refine ⟨P.β u*y,l,?_,hc'⟩
      rw [show n+1+m+1=n+2+m by omega]
      simpa only [tick,if_true,Bool.false_eq_true,if_false,mul_assoc] using
        hb.left (Span.up u ha)
    · exact False.elim (ne rfl)

theorem parse (h : Spells w n) : ∃ x l, P.Parse w n x l ∧ P.Chain l := by
  induction h with
  | nil => exact ⟨1,[],.nil .nil,List.isChain_nil⟩
  | @cons c w n _ ih =>
    obtain ⟨x,l,h,hc⟩ := ih
    rcases c with ⟨_|a,s⟩
    · exact h.tick hc s
    cases s
    · refine ⟨(P.name a)⁻¹*x,l,?_,hc⟩
      have hh := h.left (Span.atom ((P.name a)⁻¹) (by rw [P.len_inv,P.len_name]))
      rw [map_inv,P.base_name,Nat.add_comm] at hh
      exact hh
    refine ⟨P.name a*x,l,?_,hc⟩
    have hh := h.left (Span.atom (P.name a) (P.len_name a).le)
    rw [P.base_name,Nat.add_comm] at hh
    exact hh

end Parafree.Coherence.SplitHNN

end

/-!
## Britton's lemma gives a complete diagram for each null input
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

abbrev Mono : P.A ≃* P.β.range := MonoidHom.ofInjective P.mono
abbrev Ext := HNNExtension P.B P.A P.β.range P.Mono

theorem map_ext_exists : ∃ f : G →* P.Ext,
    f P.t = HNNExtension.t ∧ ∀ x, f (P.i x) = HNNExtension.of x := by
  apply P.univ
  intro a
  exact HNNExtension.equiv_eq_conj (φ := P.Mono) a

def extTail (l : List (ℤˣ × P.B)) : P.Ext :=
  (l.map (fun x => HNNExtension.t ^ (x.1 : ℤ) * HNNExtension.of x.2)).prod

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

variable {l : List (ℤˣ × P.B)}

theorem Parse.prod (h : P.Parse w n x l) (f : G →* P.Ext)
    (ht : f P.t = HNNExtension.t) (hi : ∀ a, f (P.i a) = HNNExtension.of a) :
    f (P.eval w) = HNNExtension.of x * P.extTail l := by
  induction h with
  | nil hs => rw [hs.sound,hi]; simp [extTail]
  | @cons s u v x y n k m l hs _ ih =>
    have e : f (P.eval (P.tick s)) = HNNExtension.t ^ ((dir s : ℤˣ) : ℤ) := by
      unfold SplitHNN.tick
      cases s <;> simp [dir,P.eval_stable,ht]
    rw [map_mul,map_mul,map_mul,map_mul,hs.sound,hi,e,ih]
    simp only [extTail,List.map_cons,List.prod_cons,mul_assoc]

theorem span_of_null (hw : Spells w n) (he : P.eval w = 1) : ∃ k, P.Span w 1 n k := by
  obtain ⟨x,l,h,hc⟩ := parse hw (P := P)
  obtain ⟨f,ht,hi⟩ := P.map_ext_exists
  let W : HNNExtension.NormalWord.ReducedWord P.B P.A P.β.range := ⟨x,l,hc⟩
  have hm : W.prod P.Mono ∈ (HNNExtension.of.range : Subgroup P.Ext) := by
    change HNNExtension.of x * P.extTail l ∈ _
    rw [← h.prod f ht hi,he,map_one]
    exact Subgroup.one_mem _
  have hn : l = [] := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range P.Mono W hm
  subst l
  cases h with
  | nil hs =>
    have hx : x = 1 := P.inj (hs.sound.symm.trans (he.trans P.i.map_one.symm))
    subst x
    exact ⟨_,hs⟩

end Parafree.Coherence.SplitHNN

end

/-!
## Minimizing over cyclic changes of the initial point
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

def Minimal (w : P.Input) (n k : ℕ) : Prop :=
  ∀ v j, IsConj w v → P.Span v 1 n j → k ≤ j

variable {P} {u v w : P.Input} {x y : P.B} {n m k j : ℕ}

theorem Minimal.rotate (h : P.Minimal (u*v) n k) : P.Minimal (v*u) n k := by
  intro w j hc hw
  apply h _ _ _ hw
  refine IsConj.trans ?_ hc
  exact isConj_iff.mpr ⟨v,by simp only [mul_assoc,mul_inv_cancel,mul_one]⟩

theorem minimal_exists (hw : Spells w n) (he : P.eval w = 1) :
    ∃ v k, IsConj w v ∧ P.Span v 1 n k ∧ P.Minimal v n k := by
  obtain ⟨j,hj⟩ := span_of_null hw he
  let Q (k : ℕ) := ∃ v, IsConj w v ∧ P.Span v 1 n k
  have hex : ∃ k, Q k := ⟨j,w,IsConj.refl _,hj⟩
  obtain ⟨v,hc,h⟩ := Nat.find_spec hex
  refine ⟨v,Nat.find hex,hc,h,?_⟩
  exact fun z m he hm => Nat.find_min' hex ⟨z,hc.trans he,hm⟩

theorem fills_of_minimal (D : ℕ)
    (hD : ∀ (v : P.Input) (m j : ℕ), P.Span v 1 m j → P.Minimal v m j → j ≤ D*m)
    (hw : Spells w n) (he : P.eval w = 1) : Fills P.rels w (D*n) := by
  obtain ⟨v,k,hc,h,hm⟩ := minimal_exists hw he
  obtain ⟨x,hx⟩ := isConj_iff.mp hc.symm
  rw [← hx]
  exact (h.fills.conj x).weaken (hD v n k h hm)

end Parafree.Coherence.SplitHNN

end
