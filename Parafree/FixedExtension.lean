module

public import Parafree.RegionExtension
public import Parafree.ConstantCase
import Lean.Elab.Tactic.Omega

/-!
# Extending a solution when there is a fixed point
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


theorem unique_fixed (W : World G V I Z) (hf : NoFiniteSubgroups G)
    {g : G} (hg : g ≠ 1) {x y : V} (hx : g • x = x) (hy : g • y = y) : x = y := by
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp
    (show W.atCoord x ≠ W.atCoord y from fun e => hn (W.inj e))
  let S := stabilizer G x ⊓ stabilizer G y
  have hs : (S : Set G).Finite := by
    apply (W.finite_hits x y (Set.finite_singleton i)).subset
    intro k hk
    refine ⟨i,rfl,?_⟩
    rw [mem_stabilizer_iff.mp hk.1,mem_stabilizer_iff.mp hk.2]
    exact hi
  have hm : g ∈ S := ⟨mem_stabilizer_iff.mpr hx,mem_stabilizer_iff.mpr hy⟩
  rw [hf _ hs.to_subtype,Subgroup.mem_bot] at hm
  exact hg hm

theorem fixed_solution (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hi : Function.Injective q)
    {x : V} (hx : ∀ k, q k • x = x) :
    ∃ σ : K →* F, C.Solves q σ := by
  let σ : K →* F := MonoidHom.mk' (fun k : K => C.val (q k) x)
    (fun g k => by rw [map_mul,C.mul,hx])
  refine ⟨σ,C.solves_of_stabilizers σ (fun k => C.proj _ _) (fun v =>
    ⟨1,map_one _,?_⟩)⟩
  intro k hk
  by_cases hn : q k = 1
  · have he := hi (hn.trans q.map_one.symm)
    simp [he,C.one]
  have hv := unique_fixed W hf hn hk (hx k)
  rw [hv,one_mul,mul_one]
  rfl

theorem extends_no_tests [Finite Z] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hi : Function.Injective q)
    (hH : H ≤ q.range) (hs : W.Suitable H) (hfg : q.range.FG)
    {ρ : H →* F} (hρ : C.Solves H.subtype ρ) (hn : ¬ (W.tests q H).Nonempty) :
    Extends C q ρ := by
  rcases eq_or_ne H ⊥ with rfl | he
  · have hex : ∃ v : V, ∀ k, q k • v = v := by
      rcases finite_or_infinite K with hK | hK
      · have hb := hf q.range (Finite.of_surjective q.rangeRestrict q.rangeRestrict_surjective)
        refine ⟨W.base,fun k => ?_⟩
        have hm : q k ∈ q.range := (q.rangeRestrict k).property
        rw [hb,Subgroup.mem_bot] at hm
        rw [hm,one_smul]
      exact W.fixed_of_no_tests hi hfg hn
    obtain ⟨v,hv⟩ := hex
    obtain ⟨σ,hσ⟩ := fixed_solution W C hf hi hv
    refine ⟨σ,hσ,fun k hk => ?_⟩
    have e := hi ((Subgroup.mem_bot.mp hk).trans q.map_one.symm)
    have h' : (⟨q k,hk⟩ : (⊥ : Subgroup G)) = 1 := Subsingleton.elim _ _
    rw [h',map_one,e,map_one]
  obtain ⟨P,hP,hc⟩ := hρ.gauge
  let D : Gauge C H.subtype ρ := ⟨P,hP,hc⟩
  exact D.extends_arranged W q (W.arranged_of_no_tests q hH he hf hn hfg hs) hf hi

end Parafree.Almost
