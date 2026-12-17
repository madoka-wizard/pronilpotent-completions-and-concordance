module

public import Parafree.HmlHatLimit
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Cardinality and finite rank from a topological isomorphism
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

namespace FreeIso

variable (b : FreeIso G α p) (hp : p.Prime)
variable [Finite Q] (hq : IsPGroup p Q)

def evaluate (t : G →* Q) (a : α) : Q :=
  (universal hp hq t).choose (b.e.symm (Limit.gen α p a))

theorem eval_comp {q : Limit.Free α p →* Q} (h : Limit.Continuous q) (a : α) :
    b.evaluate hp hq ((q.comp b.e.toMonoidHom).comp (unit G p)) a = q (Limit.gen α p a) := by
  let t := (q.comp b.e.toMonoidHom).comp (unit G p)
  have he : (universal hp hq t).choose = q.comp b.e.toMonoidHom :=
    (universal hp hq t).unique (universal hp hq t).choose_spec.left ⟨forward_continuous b h,rfl⟩
  rw [evaluate,he,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,b.e.apply_symm_apply]

theorem evaluate_one (t : G →* Q) (a : α) (x : G)
    (hx : atLevel G p 1 (unit G p x) = atLevel G p 1 (b.e.symm (Limit.gen α p a)))
    (ht : pSeries G p 1 ≤ t.ker) :
    b.evaluate hp hq t a = t x := by
  let u := QuotientGroup.lift _ t ht
  have hu := (continuous_level G p 1).post u
  have he : (universal hp hq t).choose = u.comp (atLevel G p 1) :=
    (universal hp hq t).unique (universal hp hq t).choose_spec.left
      ⟨hu,rfl⟩
  rw [evaluate,he,MonoidHom.comp_apply,← hx]
  rfl

theorem eval_inj : Function.Injective (b.evaluate hp hq) := by
  intro s t h
  obtain ⟨hs,hs'⟩ := (universal hp hq s).choose_spec.left
  obtain ⟨ht,ht'⟩ := (universal hp hq t).choose_spec.left
  have he := Limit.unique (backward_continuous b hs) (backward_continuous b ht)
    (fun a => congrFun h a)
  have he' : (universal hp hq s).choose = (universal hp hq t).choose := by
    apply MonoidHom.ext
    intro x
    have hh := DFunLike.congr_fun he (b.e x)
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] at hh
    exact hh
  exact hs'.symm.trans ((congrArg (fun u => MonoidHom.comp u (unit G p)) he').trans ht')

theorem eval_onto (v : α → Q) (hv : {a | v a ≠ 1}.Finite) :
    ∃ t, b.evaluate hp hq t = v := by
  obtain ⟨q,⟨hc,he⟩,_⟩ := Limit.universal hp hq v hv
  exact ⟨(q.comp b.e.toMonoidHom).comp (unit G p),funext fun a =>
    (b.eval_comp hp hq hc a).trans (he a)⟩

theorem eval_bijective [Finite α] : Function.Bijective (b.evaluate hp hq) :=
  ⟨b.eval_inj hp hq,fun v => b.eval_onto hp hq v (Set.toFinite _)⟩

end FreeIso

end Parafree.Adic.Hat

end

/-!
## A finitely generated source forces finite rank
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

theorem cp (_hp : p.Prime) : IsPGroup p (Cp p) :=
  Eq.mp (congrArg (fun m => IsPGroup p (Cp m)) (pow_one p)) (Pro.cp_group p 1)

theorem FreeIso.finite [Group.FG G] (b : FreeIso G α p) (hp : p.Prime) : Finite α := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Finite (G →* Cp p) := finite_hom_of_fg
  obtain ⟨u,hu⟩ := exists_ne (1 : Cp p)
  let v (i j : α) := if j = i then u else 1
  have hv (i : α) : {a | v i a ≠ 1}.Finite :=
    (Set.finite_singleton i).subset (fun j hj => by
      by_contra h
      exact hj (if_neg (show j ≠ i from h)))
  choose t ht using fun i => b.eval_onto hp (cp hp) (v i) (hv i)
  apply Finite.of_injective t
  intro i j h
  have he := (ht i).symm.trans ((congrArg (b.evaluate hp (cp hp)) h).trans (ht j))
  by_contra hn
  have hh := congrFun he i
  simp [v,hn,hu] at hh

def Detects (x : Fin r → G) (p : ℕ) :=
  Function.Injective (fun f : G →* Cp p => fun i => f (x i))

theorem detects_unique {x : Fin r → G} (hp : p.Prime) (hx : Detects x p)
    [Finite Q] (hq : IsPGroup p Q) :
    Function.Injective (fun f : G →* Q => fun i => f (x i)) := by
  let K := Subgroup.closure (Set.range x)
  have hc : Function.Injective (fun f : G →* Cp p => f.comp K.subtype) := by
    intro f g h
    apply hx
    funext i
    exact DFunLike.congr_fun h (⟨x i,Subgroup.subset_closure ⟨i,rfl⟩⟩ : K)
  intro f g h
  apply eq_hom_of_characters hp hq hc f g
  intro y hy
  have hl : K ≤ f.eqLocus g := (Subgroup.closure_le _).mpr
    (by rintro _ ⟨i,rfl⟩;exact congrFun h i)
  exact hl hy

theorem universal_of_card [Group.FG G] [Finite Q] (hp : p.Prime) {x : Fin r → G}
    (hx : Detects x p) (hq : IsPGroup p Q) (hc : Nat.card (G →* Q) = Nat.card Q ^ r) :
    UniversalTuple x Q := by
  let _ : Finite (G →* Q) := finite_hom_of_fg
  let _ := Fintype.ofFinite (G →* Q)
  let _ := Fintype.ofFinite Q
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨detects_unique hp hx hq,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  rw [Fintype.card_fun,Fintype.card_fin]
  exact hc

end Parafree.Adic.Hat

end

/-!
## Recovering a tuple in the original group
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

/-- Only the first quotient is needed to choose the elements in the original group. -/
theorem FreeIso.tuple [Group.FG G] (b : FreeIso G α p) (hp : p.Prime) :
    FreeCompletion G p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := b.finite hp
  let _ := Fintype.ofFinite α
  let e := Fintype.equivFin α
  choose x hx using fun a : α => QuotientGroup.mk'_surjective (pSeries G p 1)
    (atLevel G p 1 (b.e.symm (Limit.gen α p a)))
  let y := x ∘ e.symm
  have hc (t : G →* Cp p) : pSeries G p 1 ≤ t.ker := by
    intro g hg
    obtain ⟨hg',hh⟩ := mem_pStep.mp hg
    exact hh (t.comp (⊤ : Subgroup G).subtype)
  have he (f : G →* Cp p) (a : α) : b.evaluate hp (cp hp) f a = f (x a) :=
    b.evaluate_one hp (cp hp) f a (x a) (hx a) (hc f)
  have hd : Detects y p := by
    intro f g h
    apply b.eval_inj hp (cp hp)
    funext a
    rw [he,he]
    have hh : f (x (e.symm (e a))) = g (x (e.symm (e a))) := congrFun h (e a)
    rwa [e.symm_apply_apply] at hh
  refine ⟨Fintype.card α,y,?_⟩
  intro Q _ _ hq
  apply universal_of_card hp hd hq
  rw [Nat.card_congr (Equiv.ofBijective _ (b.eval_bijective hp hq)),Nat.card_fun,
    Nat.card_eq_fintype_card (α := α)]

theorem counts_good [Group.FG G] (hp : p.Prime) (h : CountsPLifts.{0,0} G p r) :
    Good G p r := by
  obtain ⟨T,ga,fa,ht,hE⟩ := h.decomposition hp
  refine ⟨T,ga,fa,?_,hE⟩
  intro hd
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨t,he⟩ := exists_prime_addOrderOf_dvd_card p hd
  have hz : p • t = 0 := he ▸ addOrderOf_nsmul_eq_zero t
  have ht0 : t = 0 := ht (hz.trans (smul_zero p).symm)
  rw [ht0,addOrderOf_zero] at he
  exact hp.ne_one he.symm

theorem counts_tuple [Group.FG G] (hp : p.Prime) (h : CountsPLifts.{0,0} G p r) :
    ∃ x : Fin r → G, ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q → UniversalTuple x Q := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := (counts_good hp h).characters
  exact ⟨x,fun Q _ _ hq => universal_of_card hp hx.1 hq (h.card_hom Q hq)⟩

end Parafree.Adic.Hat

end
