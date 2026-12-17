module

public import Parafree.NoCuts
public import Parafree.CoreOrientation
import Lean.Elab.Tactic.Omega

/-!
# Incompatible changes in two distinct blocks produce a relative cut
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {A B : Set K}


variable (hH : H ≤ q.range) (hi : H ≠ ⊥) (hf : NoFiniteSubgroups G)

include hH hi hf in
theorem pair_condition (hn : ¬ (W.tests q H).Nonempty)
    (hfg : q.range.FG) (hs : W.Suitable H) {a b : K}
    (hne : (q a)⁻¹ * q b ∉ H) {i j : I} (hi' : i ∈ W.block q H a) (hj : j ∈ W.block q H b)
    (hx : x ∈ W.core q.range) :
    W.atCoord x i = W.atCoord (q b • W.base) i ∨
    W.atCoord x j = W.atCoord (q a • W.base) j := by
  by_contra! h
  let A := {k : K | W.atCoord (q k • W.base) i = W.atCoord x i}
  let B := {k : K | W.atCoord (q k • W.base) j = W.atCoord x j}
  have hl : W.Local q (A ∩ B) := Local.inter W q (W.local_eq q _ _) (W.local_eq q _ _)
  have hr : Relative q H (A ∩ B) := by
    intro g k he
    by_cases h₁ : i ∈ W.block q H g
    · have hga := W.intersects_of_no_tests q hH hi hf hn hfg hs hi' h₁
      have hja : j ∉ W.block q H a :=
        fun hj' => hne (W.intersects_of_no_tests q hH hi hf hn hfg hs hj' hj)
      have hgk : (q a)⁻¹ * q k ∈ H := by simpa [mul_assoc] using H.mul_mem hga he
      simp only [A,B,Set.mem_inter_iff,Set.mem_ofPred,← W.agree_outside_block q hga hja,
        ← W.agree_outside_block q hgk hja,h.2.symm,and_false]
    by_cases h₂ : j ∈ W.block q H g
    · have hgb := W.intersects_of_no_tests q hH hi hf hn hfg hs hj h₂
      have hib : i ∉ W.block q H b :=
        fun hi'' => hne (W.intersects_of_no_tests q hH hi hf hn hfg hs hi' hi'')
      have hgk : (q b)⁻¹ * q k ∈ H := by simpa [mul_assoc] using H.mul_mem hgb he
      simp only [A,B,Set.mem_inter_iff,Set.mem_ofPred,← W.agree_outside_block q hgb hib,
        ← W.agree_outside_block q hgk hib,h.1.symm,false_and]
    simp only [A,B,Set.mem_inter_iff,Set.mem_ofPred,W.agree_outside_block q he h₁,
      W.agree_outside_block q he h₂]
  obtain ⟨k,hk⟩ := W.approximate q hx _ ((Set.finite_singleton i).insert j)
  have hm : k ∈ A ∩ B := ⟨hk i (by simp),hk j (by simp)⟩
  have he := (W.constant_of_no_tests q hH hi hf hn hl hr k a).mp hm
  exact h.2 he.2.symm

end Parafree.Almost.World
