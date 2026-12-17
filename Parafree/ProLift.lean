module

public import Parafree.ProThrough
import Lean.Elab.Tactic.Omega

/-!
# Solving finite p-group lifting problems from every subgroup of the completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

theorem wreath_refine (hp : p.Prime) [Finite B] [Finite D]
    (hb : IsPGroup p B) (hd : IsPGroup p D)
    (q : G →* B) (U : Subgroup G) (h : q.ker ≤ U) (t : U →* D) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ a : G →* R, (a.comp U.subtype).ker ≤ t.ker := by
  let _ : Fact p.Prime := ⟨hp⟩
  let W := q.ker
  have hw : IsPGroup p (G ⧸ W) :=
    (hb.to_subgroup q.range).of_equiv (QuotientGroup.quotientKerEquivRange q).symm
  let s := Wreath.Transversal.choose W
  let φ := t.comp (Subgroup.inclusion h)
  let a := s.induce φ 1
  have ha := Wreath.isPGroup hd hw
  have hq : IsPGroup p (G ⧸ a.ker) :=
    (ha.to_subgroup a.range).of_equiv (QuotientGroup.quotientKerEquivRange a).symm
  refine ⟨_,inferInstance,inferInstance,hq,QuotientGroup.mk' a.ker,?_⟩
  intro x hx
  have he : a x.val = 1 := (QuotientGroup.eq_one_iff _).mp hx
  have hxw : x.val ∈ W :=
    (QuotientGroup.eq_one_iff x.val).mp (congrArg RegularWreathProduct.right he)
  have hl := congrArg (fun z : D ≀ᵣ (G ⧸ W) => z.left 1) he
  have hr : s.loop x.val 1 = ⟨x.val,hxw⟩ := s.loop_subgroup ⟨_,hxw⟩
  change φ ⟨x.val,hxw⟩ = 1
  simpa [a,hr] using hl

variable {e : G →* P α} {f : G →* B}

/-- Pull the finite problem back to a subgroup of the actual free group. The
wreath product gives a finite p-group test on the whole group retaining the lift.
Simultaneous approximation in two finite images then defines a lift on G. -/
theorem Small.lift [Finite D] (h : Small p e f) (hp : p.Prime) (hd : IsPGroup p D)
    (π : D →* B) (hs : Function.Surjective π) :
    ∃ k : G →* D, Small p e k ∧ π.comp k = f := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := h
  let a := q.comp (unit (FreeGroup α))
  let b := q.comp e
  let U := b.range.comap a
  obtain ⟨l,_,hl⟩ := through b f (a.comp U.subtype) hk (fun x => x.property)
  obtain ⟨t,ht⟩ := free_lift π hs l
  obtain ⟨S,hs',hsf,hS,z,hz⟩ := wreath_refine hp hR hd a U (MonoidHom.ker_le_comap _ _) t
  let _ := hS.isNilpotent
  obtain ⟨w,hw,hw'⟩ := extend_nil z
  have ha (x : G) : ∃ u : U, a u.val = b x ∧ z u.val = w (e x) := by
    obtain ⟨v,hv⟩ := (hq.prod hw).range (e x)
    have h₁ : a v = b x := congrArg Prod.fst hv
    have h₂ : w (unit _ v) = w (e x) := congrArg Prod.snd hv
    exact ⟨⟨v,MonoidHom.mem_range.mpr ⟨x,h₁.symm⟩⟩,h₁,(hw' v).symm.trans h₂⟩
  obtain ⟨k,hk',he⟩ := through (z.comp U.subtype) t (w.comp e) hz
    (fun x => (ha x).imp fun _ h => h.2)
  refine ⟨k,(small_test hS hw e).of_ker hk',MonoidHom.ext fun x => ?_⟩
  obtain ⟨u,hu,hu'⟩ := ha x
  rw [MonoidHom.comp_apply,he _ _ hu',← MonoidHom.comp_apply,ht]
  exact hl _ _ hu.symm

end Parafree.Pro
