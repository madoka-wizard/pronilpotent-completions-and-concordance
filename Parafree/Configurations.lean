module

public import Parafree.AffineTree
public import Mathlib.Data.Set.Finite.Lattice
import Lean.Elab.Tactic.Omega

/-!
# Actions on a class of almost equal configurations
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}


/-- Only equality of entries is required to be carried to equality of entries.
The action may permute the values separately at each coordinate. -/
structure World (G : Type u) [Group G] (V : Type v) [MulAction G V] (I : Type w)
    [MulAction G I] (Z : Type z) where
  base : V
  atCoord : V → I → Z
  inj : Function.Injective atCoord
  finite : ∀ x y, {i | atCoord x i ≠ atCoord y i}.Finite
  realize : ∀ f : I → Z, {i | f i ≠ atCoord base i}.Finite → ∃ v, atCoord v = f
  free : ∀ i : I, Function.Injective (fun g : G => g • i)
  move : ∀ (g : G) (x y : V) (i : I),
    atCoord (g • x) (g • i) = atCoord (g • y) (g • i) ↔ atCoord x i = atCoord y i

namespace World

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

def changes (x y : V) := {i | W.atCoord x i ≠ W.atCoord y i}
def active (H : Subgroup G) := {i | ∃ g ∈ H, i ∈ W.changes (g • W.base) W.base}
def core (H : Subgroup G) := {x : V | ∀ S : Set I, S.Finite →
  ∃ g ∈ H, ∀ i ∈ S, W.atCoord (g • W.base) i = W.atCoord x i}

theorem mem_changes : i ∈ W.changes x y ↔ W.atCoord x i ≠ W.atCoord y i := Iff.rfl

theorem mem_changes_smul (g : G) :
    i ∈ W.changes (g • x) (g • y) ↔ g⁻¹ • i ∈ W.changes x y := by
  rw [mem_changes,mem_changes,ne_eq,ne_eq,← W.move g x y,smul_inv_smul]

theorem changes_translate (g : G) (x y : V) :
    W.changes (g • x) (g • y) = (fun i => g • i) '' W.changes x y := by
  ext i
  rw [mem_changes_smul]
  exact ⟨fun h => ⟨g⁻¹ • i,h,smul_inv_smul _ _⟩,
    fun ⟨j,hj,e⟩ => by rw [← e,inv_smul_smul]; exact hj⟩

theorem mem_active_of_change {g : G} (hg : g ∈ H)
    (hi : i ∈ W.changes (g • W.base) W.base) : i ∈ W.active H := ⟨g,hg,hi⟩

theorem fixed_outside {g : G} (hg : g ∈ H) (hi : i ∉ W.active H) :
    W.atCoord (g • W.base) i = W.atCoord W.base i :=
  Classical.byContradiction (fun h => hi ⟨g,hg,h⟩)

theorem active_mono (h : H ≤ L) : W.active H ⊆ W.active L := by
  rintro i ⟨g,hg,hi⟩
  exact ⟨g,h hg,hi⟩

theorem active_smul {g : G} (hg : g ∈ H) (hi : i ∈ W.active H) :
    g • i ∈ W.active H := by
  obtain ⟨k,hk,h⟩ := hi
  by_contra hn
  apply h
  apply (W.move g _ _ i).mp
  rw [← mul_smul,W.fixed_outside (H.mul_mem hg hk) hn,W.fixed_outside hg hn]

theorem active_smul_iff {g : G} (hg : g ∈ H) : g • i ∈ W.active H ↔ i ∈ W.active H := by
  refine ⟨fun h => ?_,W.active_smul hg⟩
  simpa only [inv_smul_smul] using W.active_smul (H.inv_mem hg) h

theorem smul_base_core {g : G} (hg : g ∈ H) : g • W.base ∈ W.core H :=
  fun _ _ => ⟨g,hg,fun _ _ => rfl⟩

theorem base_core (H : Subgroup G) : W.base ∈ W.core H := by
  simpa using W.smul_base_core (H.one_mem)

theorem core_smul {g : G} (hg : g ∈ H) (hx : x ∈ W.core H) : g • x ∈ W.core H := by
  intro S hs
  obtain ⟨k,hk,he⟩ := hx _ (hs.image fun i => g⁻¹ • i)
  refine ⟨g*k,H.mul_mem hg hk,fun i hi => ?_⟩
  have ht := (W.move g _ _ _).mpr (he _ ⟨i,hi,rfl⟩)
  rwa [smul_inv_smul,← mul_smul] at ht

theorem core_agrees (hx : x ∈ W.core H) (hi : i ∉ W.active H) :
    W.atCoord x i = W.atCoord W.base i := by
  obtain ⟨g,hg,h⟩ := hx _ (Set.finite_singleton i)
  exact (h i rfl).symm.trans (W.fixed_outside hg hi)

theorem finite_hits (x y : V) {S : Set I} (hs : S.Finite) :
    {g : G | ∃ i ∈ S, i ∈ W.changes (g • x) (g • y)}.Finite := by
  apply (hs.biUnion (t := fun i => {g : G | i ∈ W.changes (g • x) (g • y)}) ?_).subset
  · rintro g ⟨i,hi,he⟩
    exact Set.mem_biUnion hi he
  intro i _
  apply ((W.finite x y).preimage
    (show Set.InjOn (fun g : G => g⁻¹ • i) _ from
      ((W.free i).comp inv_injective).injOn)).subset
  exact fun g h => (W.mem_changes_smul g).mp h

theorem core_of_infinite_stabilizer (hx : {g ∈ H | g • x = x}.Infinite) : x ∈ W.core H := by
  intro S hs
  obtain ⟨g,⟨hg,he⟩,hne⟩ := hx.exists_notMem_finite (W.finite_hits W.base x hs)
  refine ⟨g,hg,fun i hi => ?_⟩
  by_contra hn
  exact hne ⟨i,hi,by rw [he]; exact hn⟩

end World

end Parafree.Almost
