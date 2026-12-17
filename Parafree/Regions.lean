module

public import Parafree.BlockPair
import Lean.Elab.Tactic.Omega

/-!
# The configuration regions for translates of a subgroup
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {a b c : K}


def region (H : Subgroup G) (a : K) : Set V :=
  {v | ∀ i ∉ W.block q H a, W.atCoord v i = W.atCoord (q a • W.base) i}

theorem anchor_mem (H : Subgroup G) (a : K) : q a • W.base ∈ W.region q H a :=
  fun _ _ => rfl

theorem base_mem (H : Subgroup G) : W.base ∈ W.region q H 1 := by
  simpa using W.anchor_mem q H 1

theorem region_same (he : (q a)⁻¹ * q b ∈ H) : W.region q H a = W.region q H b := by
  ext v
  constructor
  · intro hv i hi
    rw [← W.block_same q he] at hi
    exact (hv i hi).trans (W.agree_outside_block q he hi)
  · intro hv i hi
    have h := W.agree_outside_block q he hi
    rw [W.block_same q he] at hi
    exact (hv i hi).trans h.symm

theorem region_smul {v : V} (hv : v ∈ W.region q H a) (g : K) :
    q g • v ∈ W.region q H (g*a) := by
  intro i hi
  rw [map_mul,mul_smul,← W.move (q g)⁻¹, inv_smul_smul,inv_smul_smul]
  apply hv
  rw [W.mem_block q] at hi ⊢
  simpa [mul_smul] using hi

theorem region_unique (hx : x ∈ W.region q H a) (hy : y ∈ W.region q H a)
    (he : ∀ i ∈ W.block q H a, W.atCoord x i = W.atCoord y i) : x = y := by
  apply W.inj
  funext i
  by_cases hi : i ∈ W.block q H a
  · exact he _ hi
  exact (hx i hi).trans (hy i hi).symm

def Fits (H : Subgroup G) (v : V) : Prop :=
  (∀ i ∉ W.active q.range, W.atCoord v i = W.atCoord W.base i) ∧
  ∀ a b : K, (q a)⁻¹ * q b ∉ H → ∀ i ∈ W.block q H a, ∀ j ∈ W.block q H b,
    W.atCoord v i = W.atCoord (q b • W.base) i ∨
    W.atCoord v j = W.atCoord (q a • W.base) j

structure Arranged (H : Subgroup G) : Prop where
  sub : H ≤ q.range
  cover : ∀ i ∈ W.active q.range, ∃ a : K, i ∈ W.block q H a
  meet : ∀ {i a b}, i ∈ W.block q H a → i ∈ W.block q H b → (q a)⁻¹ * q b ∈ H
  fits : ∀ x ∈ W.core q.range, W.Fits q H x

theorem arranged_of_no_tests (hH : H ≤ q.range) (hi : H ≠ ⊥) (hf : NoFiniteSubgroups G)
    (hn : ¬ (W.tests q H).Nonempty) (hfg : q.range.FG) (hs : W.Suitable H) :
    W.Arranged q H where
  sub := hH
  cover i h := by
    rw [W.spread_of_no_tests q hH hi hf hn] at h
    obtain ⟨_,⟨a,rfl⟩,j,hj,e⟩ := h
    exact ⟨a,j,hj,e⟩
  meet := W.intersects_of_no_tests q hH hi hf hn hfg hs
  fits _ h := ⟨fun _ hi => W.core_agrees h hi,
    fun _ _ he _ h₁ _ h₂ => W.pair_condition q hH hi hf hn hfg hs he h₁ h₂ h⟩

variable {W q}

theorem Arranged.anchor (R : W.Arranged q H) (a : K) : W.Fits q H (q a • W.base) :=
  R.fits _ (W.smul_base_core (q.rangeRestrict a).property)

theorem Arranged.region_fits (R : W.Arranged q H) (hx : x ∈ W.region q H a) :
    W.Fits q H x := by
  refine ⟨fun i hi => (hx i (mt (fun h => W.block_mono q R.sub h) hi)).trans
    ((R.anchor a).1 i hi), ?_⟩
  intro b c hbc i hi j hj
  by_cases hia : i ∈ W.block q H a
  · right
    have hja : j ∉ W.block q H b := fun h => hbc (R.meet h hj)
    exact (show x ∈ W.region q H b by rw [← W.region_same q (R.meet hia hi)]; exact hx) _ hja
  by_cases hja : j ∈ W.block q H a
  · left
    have hic : i ∉ W.block q H c := fun h => hbc (R.meet hi h)
    exact (show x ∈ W.region q H c by rw [← W.region_same q (R.meet hja hj)]; exact hx) _ hic
  rw [hx i hia,hx j hja]
  exact (R.anchor a).2 _ _ hbc _ hi _ hj

end Parafree.Almost.World
