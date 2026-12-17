module

public import Parafree.Suitable
public import Parafree.ConfigurationCuts
import Lean.Elab.Tactic.Omega

/-!
# Active blocks in the absence of a proper relative cut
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
theorem Relative.infinite (h : Relative q H A) (ha : A.Nonempty) : A.Infinite := by
  obtain ⟨x,hx⟩ := ha
  intro hfin
  apply hi
  apply hf
  suffices (H : Set G).Finite from this.to_subtype
  apply (hfin.image fun k => (q x)⁻¹ * q k).subset
  intro t ht
  obtain ⟨y,hy⟩ := hH ht
  have he : (q x)⁻¹ * q (x*y) = t := by rw [map_mul,inv_mul_cancel_left,hy]
  exact ⟨x*y,(h _ _ (by rwa [he])).mp hx,he⟩

include hH hi hf in
theorem constant_of_no_tests (hn : ¬ (W.tests q H).Nonempty)
    (hl : W.Local q A) (hr : Relative q H A) (a b : K) : a ∈ A ↔ b ∈ A := by
  by_contra he
  have h₁ : A.Nonempty := by
    by_contra h'
    exact he ⟨fun h => False.elim (h' ⟨a,h⟩), fun h => False.elim (h' ⟨b,h⟩)⟩
  have h₂ : Aᶜ.Nonempty := by
    by_contra h'
    exact he ⟨fun _ => Classical.byContradiction fun h => h' ⟨b,h⟩,
      fun _ => Classical.byContradiction fun h => h' ⟨a,h⟩⟩
  exact hn ⟨A,hl,hr,Relative.infinite q hH hi hf hr h₁,
    Relative.infinite q hH hi hf (Relative.compl q hr) h₂⟩

def block (H : Subgroup G) (a : K) := (fun j => q a • j) '' W.active H

theorem mem_block {a : K} : i ∈ W.block q H a ↔ (q a)⁻¹ • i ∈ W.active H :=
  ⟨fun ⟨_,hj,e⟩ => by rw [← e,inv_smul_smul]; exact hj,
   fun hi => ⟨_,hi,smul_inv_smul _ _⟩⟩

theorem agree_outside_block {a b : K} (ha : (q a)⁻¹ * q b ∈ H) (hi : i ∉ W.block q H a) :
    W.atCoord (q a • W.base) i = W.atCoord (q b • W.base) i := by
  rw [← W.move (q a)⁻¹, inv_smul_smul, ← mul_smul]
  exact (W.fixed_outside ha (mt (W.mem_block q).mpr hi)).symm

theorem local_eq (i : I) (z : Z) :
    W.Local q {k | W.atCoord (q k • W.base) i = z} := by
  refine ⟨{i},Set.finite_singleton i,fun x y he => ?_⟩
  simp only [Set.mem_ofPred,he i rfl]

include hH hi hf in
theorem spread_of_no_tests (hn : ¬ (W.tests q H).Nonempty) :
    W.active q.range = spread q.range (W.active H) := by
  apply Set.Subset.antisymm
  · rintro i ⟨_,⟨k,rfl⟩,hne⟩
    by_contra ht
    let A := {k | W.atCoord (q k • W.base) i = W.atCoord W.base i}
    have hr : Relative q H A := by
      intro x y he
      have h : i ∉ W.block q H x := by
        rintro ⟨j,hj,e⟩
        exact ht ⟨_,(q.rangeRestrict x).property,j,hj,e⟩
      simp only [A,Set.mem_ofPred, W.agree_outside_block q he h]
    exact hne ((W.constant_of_no_tests q hH hi hf hn (W.local_eq q i _) hr 1 k).mp
      (by simp))
  · rw [← W.spread_active q.range]
    exact spread_mono le_rfl (W.active_mono hH)

include hH in
theorem block_mono {a : K} : W.block q H a ⊆ W.active q.range := by
  rintro i ⟨j,hj,rfl⟩
  exact W.active_smul ((q.rangeRestrict _).property) (W.active_mono hH hj)

theorem block_same {a b : K} (ha : (q a)⁻¹ * q b ∈ H) : W.block q H a = W.block q H b := by
  ext i
  rw [W.mem_block q,W.mem_block q,← W.active_smul_iff ha (i := (q b)⁻¹ • i),
    mul_smul,smul_inv_smul]

include hH hi hf in
theorem intersects_of_no_tests (hn : ¬ (W.tests q H).Nonempty)
    (hfg : q.range.FG) (hs : W.Suitable H) {a b : K}
    (hi' : i ∈ W.block q H a) (hj : i ∈ W.block q H b) : (q a)⁻¹ * q b ∈ H := by
  rw [W.mem_block q] at hi' hj
  have he := W.spread_of_no_tests q hH hi hf hn
  exact hs q.range hH hfg he _ (q.range.mul_mem (q.range.inv_mem ((q.rangeRestrict a).property))
    ((q.rangeRestrict b).property)) _ hj (by rwa [mul_smul,smul_inv_smul])

end Parafree.Almost.World
