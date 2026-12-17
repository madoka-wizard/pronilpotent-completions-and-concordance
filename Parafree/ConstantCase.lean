module

public import Parafree.NoCuts
import Lean.Elab.Tactic.Omega

/-!
# A fixed configuration when no two infinite sides exist
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {a b c : K}


def Eventual (f : I → Z) : Prop :=
  ∀ i, {k : K | W.atCoord (q k • W.base) i ≠ f i}.Finite

theorem eventual_exists [Infinite K] [Finite Z] (hq : Function.Injective q)
    (hn : ¬ (W.tests q ⊥).Nonempty) : ∃ f : I → Z, W.Eventual q f := by
  have hex (i : I) : ∃ z, {k : K | W.atCoord (q k • W.base) i = z}.Infinite := by
    by_contra he
    have hf (z : Z) : {k : K | W.atCoord (q k • W.base) i = z}.Finite :=
      Classical.byContradiction fun h => he ⟨z,h⟩
    exact (Set.infinite_univ (α := K)) ((Set.finite_iUnion hf).subset fun x _ =>
      Set.mem_iUnion.mpr ⟨_,rfl⟩)
  choose f hf using hex
  refine ⟨f,fun i => ?_⟩
  by_contra he
  refine hn ⟨_,W.local_eq q i (f i),?_,hf i,he⟩
  intro g h hg
  rw [Subgroup.mem_bot,inv_mul_eq_one] at hg
  rw [hq hg]

variable {q W} {f : I → Z} [Infinite K]

theorem Eventual.move (h : W.Eventual q f) (g : K) (i : I) (v : V) :
    f (q g • i) = W.atCoord (q g • v) (q g • i) ↔ f i = W.atCoord v i := by
  have hpre := (h (q g • i)).preimage
    (show Function.Injective (fun k : K => g*k) from fun _ _ e => mul_left_cancel e).injOn
  obtain ⟨k,_,hn⟩ := Set.infinite_univ.exists_notMem_finite ((h i).union hpre)
  have he : W.atCoord (q k • W.base) i = f i :=
    Classical.byContradiction fun he => hn (Or.inl he)
  have he' : W.atCoord (q (g*k) • W.base) (q g • i) = f (q g • i) :=
    Classical.byContradiction fun he => hn (Or.inr he)
  rw [← he',map_mul,mul_smul, W.move,he]

theorem Eventual.active (h : W.Eventual q f) {i : I}
    (hi : f i ≠ W.atCoord W.base i) : i ∈ W.active q.range := by
  obtain ⟨k,_,hn⟩ := Set.infinite_univ.exists_notMem_finite (h i)
  exact ⟨q k,(q.rangeRestrict k).property,fun e => hi ((not_not.mp hn).symm.trans e)⟩

theorem Eventual.finite_orbit (h : W.Eventual q f) (i : I) :
    {k : K | f (q k • i) ≠ W.atCoord W.base (q k • i)}.Finite := by
  apply ((h i).preimage (show Function.Injective (fun k : K => k⁻¹)
    from inv_injective).injOn).subset
  intro k hk he
  apply hk
  have e := (h.move k i (q k⁻¹ • W.base)).mpr he.symm
  simpa using e

theorem Eventual.exists_fixed (h : W.Eventual q f) (hfg : q.range.FG) :
    ∃ v : V, ∀ k, q k • v = v := by
  obtain ⟨J,hJ⟩ := W.finite_generators hfg
  have hs : {i | f i ≠ W.atCoord W.base i}.Finite := by
    apply (J.finite_toSet.biUnion (t := fun j =>
      (fun k : K => q k • j) '' {k : K | f (q k • j) ≠ W.atCoord W.base (q k • j)})
      fun j _ => (h.finite_orbit j).image _).subset
    intro i hi
    have hm := h.active hi
    rw [hJ] at hm
    obtain ⟨_,⟨k,rfl⟩,j,hj,rfl⟩ := hm
    exact Set.mem_biUnion hj ⟨k,hi,rfl⟩
  obtain ⟨v,hv⟩ := W.realize f hs
  refine ⟨v,fun g => W.inj ?_⟩
  funext i
  have e := (h.move g ((q g)⁻¹ • i) v).mpr (by rw [hv])
  rw [smul_inv_smul] at e
  rw [hv,e]

theorem fixed_of_no_tests [Finite Z] (hq : Function.Injective q) (hfg : q.range.FG)
    (hn : ¬ (W.tests q ⊥).Nonempty) : ∃ v : V, ∀ k, q k • v = v := by
  obtain ⟨_,h⟩ := W.eventual_exists q hq hn
  exact h.exists_fixed hfg

end Parafree.Almost.World
