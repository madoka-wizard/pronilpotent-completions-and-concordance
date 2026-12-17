module

public import Parafree.IndependenceLimit
public import Parafree.ModelHull
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous coset independence for the residual tower
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

open MonoidAlgebra


open Filter

theorem finite_injective {R : ℕ → Type v} [∀ i, Group (R i)] (q : ∀ i, G →* R i)
    (hs : ∀ x : G, x ≠ 1 → ∀ᶠ i in along, q i x ≠ 1)
    (S : Finset G) : ∀ᶠ i in along, Set.InjOn (q i) (S : Set G) := by
  have hp (x y : G) : ∀ᶠ i in along, q i x = q i y → x = y := by
    by_cases hn : x = y
    · exact Eventually.of_forall fun _ _ => hn
    filter_upwards [hs (x*y⁻¹) (mt mul_inv_eq_one.mp hn)] with i hi he
    exact False.elim (hi (by rw [map_mul,map_inv,he,mul_inv_cancel]))
  have hl : ∀ᶠ i in along, ∀ x : ↥S, ∀ y : ↥S, q i x.val = q i y.val → x.val = y.val :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => hp _ _
  exact hl.mono fun _ h _ hx _ hy => h ⟨_,hx⟩ ⟨_,hy⟩

theorem push_injOn {f : G →* Q} {S : Finset G} (hf : Set.InjOn f (S : Set G))
    {x y : GroupRing G p} (hx : x.coeff.support ⊆ S) (hy : y.coeff.support ⊆ S)
    (he : push p f x = push p f y) : x = y := by
  exact MonoidAlgebra.ext (Finsupp.mapDomain_injOn (M := ZMod p) _ hf hx hy
    (congrArg MonoidAlgebra.coeff he))

namespace Tower

variable (T : Tower G) (hp : p.Prime)

noncomputable abbrev level (i : ℕ) := (T.model hp i).D

noncomputable abbrev stages := Limit (T.level hp)

noncomputable def canonical : T.stages hp := Classical.choice (limit_exists _)

noncomputable def embed (L : T.stages hp) : GroupRing G p →+* L.D where
  toFun x := L.out fun i => (T.model hp i).ρ (push p (QuotientGroup.mk' (T.N i)) x)
  map_zero' := by simp only [map_zero];exact L.out.map_zero
  map_one' := by simp only [map_one];exact L.out.map_one
  map_add' x y := by rw [← map_add];exact congrArg L.out (funext fun i => by simp only [map_add];rfl)
  map_mul' x y := by rw [← map_mul];exact congrArg L.out (funext fun i => by simp only [map_mul];rfl)

theorem eventually_avoid (x : G) (hx : x ≠ 1) :
    ∀ᶠ i in along, QuotientGroup.mk' (T.N i) x ≠ 1 := by
  obtain ⟨j,hj⟩ := T.sep _ hx
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with i hi
  exact fun h => hj (T.antitone hi ((QuotientGroup.eq_one_iff _).mp h))

theorem embed_faithful (L : T.stages hp) : Function.Injective (T.embed hp L) := by
  classical
  intro x y he
  let q (i) := QuotientGroup.mk' (T.N i)
  have he' : ∀ᶠ i in along, (T.model hp i).ρ (push p (q i) x) =
      (T.model hp i).ρ (push p (q i) y) := (L.eq _ _).mp he
  obtain ⟨i,hi,hu⟩ := (he'.and (finite_injective q T.eventually_avoid
    (x.coeff.support ∪ y.coeff.support))).exists
  exact push_injOn hu Finset.subset_union_left Finset.subset_union_right
    ((T.model hp i).faithful hi)

noncomputable def limitModel (L : T.stages hp) : Model G p :=
  ⟨L.D,T.embed hp L,T.embed_faithful hp L⟩

noncomputable def stageAct (i : ℕ) : G →* T.level hp i :=
  (T.model hp i).act.comp (QuotientGroup.mk' (T.N i))

theorem limit_act (L : T.stages hp) : (T.limitModel hp L).act = L.act (T.stageAct hp) := by
  ext g
  change L.out (fun i => (T.model hp i).ρ
    (push p (QuotientGroup.mk' (T.N i)) (regular G p g))) = _
  apply congrArg L.out
  funext i
  rw [push_reg]
  rfl

theorem independent (L : T.stages hp) {H : Subgroup G} {j : ℕ} (hj : T.N j ≤ H) :
    Independent (T.limitModel hp L).act H := by
  rw [T.limit_act]
  apply L.independent
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with i hi
  refine Independent.pullback _ ?_
    ((T.model hp i).independent _ hp (T.indicable i) (T.virtAb i))
  rw [QuotientGroup.ker_mk']
  exact (T.antitone hi).trans hj

end Tower

end Parafree.Fractions
