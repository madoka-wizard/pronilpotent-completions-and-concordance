module

public import Parafree.ConfigurationCuts
public import Parafree.WallTree
import Lean.Elab.Tactic.Omega

/-!
# The action on the pointwise closure maps to the tree of orientations
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {A B : Set K}


open Cuts

def realizes (A : Set K) (v : V) : Prop :=
  ∃ S : Set I, S.Finite ∧ ∀ x : K,
    (∀ i ∈ S, W.atCoord (q x • W.base) i = W.atCoord v i) → x ∈ A

theorem approximate (hv : x ∈ W.core q.range) (S : Set I) (hs : S.Finite) :
    ∃ k : K, ∀ i ∈ S, W.atCoord (q k • W.base) i = W.atCoord x i := by
  obtain ⟨_,⟨k,rfl⟩,he⟩ := hv S hs
  exact ⟨k,he⟩

theorem realizes_iff (hv : x ∈ W.core q.range) {S : Set I} (hs : S.Finite)
    (ht : ∀ a b : K, (∀ i ∈ S, W.atCoord (q a • W.base) i = W.atCoord (q b • W.base) i) →
      (a ∈ A ↔ b ∈ A)) {k : K}
    (hk : ∀ i ∈ S, W.atCoord (q k • W.base) i = W.atCoord x i) :
    W.realizes q A x ↔ k ∈ A := by
  constructor
  · rintro ⟨T,ht',ha⟩
    obtain ⟨g,hg⟩ := W.approximate q hv _ (hs.union ht')
    exact (ht k g (fun i hi => (hk i hi).trans (hg i (Or.inl hi)).symm)).mpr
      (ha g (fun i hi => hg i (Or.inr hi)))
  · intro hm
    exact ⟨S,hs,fun g hg => (ht k g fun i hi => (hk i hi).trans (hg i hi).symm).mp hm⟩

theorem realizes_smul (v : V) (g : K) :
    W.realizes q A (q g • v) ↔ W.realizes q (wall A g⁻¹) v := by
  constructor
  · rintro ⟨S,hs,ha⟩
    refine ⟨_,hs.image (fun i => (q g)⁻¹ • i),fun x hx => ?_⟩
    rw [mem_wall,inv_inv]
    apply ha
    intro i hi
    have e := (W.move (q g) _ _ _).mpr (hx _ ⟨i,hi,rfl⟩)
    simpa [mul_smul] using e
  · rintro ⟨S,hs,ha⟩
    refine ⟨_,hs.image (fun i => q g • i),fun x hx => ?_⟩
    have he := ha (g⁻¹*x) (fun i hi => (W.move (q g) _ _ i).mp (by
      simpa [mul_smul] using hx _ ⟨i,hi,rfl⟩))
    simpa [mem_wall] using he

theorem realizes_base (h : W.Local q A) : W.realizes q A W.base ↔ 1 ∈ A := by
  obtain ⟨S,hs,ht⟩ := h
  exact W.realizes_iff q (W.base_core _) hs ht (k := 1) (by simp)

theorem side_meet (h : W.Local q A) (hv : x ∈ W.core q.range) (s t : K) :
    ∃ k : K, (k ∈ wall A s ↔ W.realizes q (wall A s) x) ∧
      (k ∈ wall A t ↔ W.realizes q (wall A t) x) := by
  obtain ⟨S,hs,he⟩ := Local.wall W q h s
  obtain ⟨T,ht,hf⟩ := Local.wall W q h t
  obtain ⟨k,hk⟩ := W.approximate q hv _ (hs.union ht)
  exact ⟨k,(W.realizes_iff q hv hs he (k := k) fun i hi => hk _ (Or.inl hi)).symm,
    (W.realizes_iff q hv ht hf (k := k) fun i hi => hk _ (Or.inr hi)).symm⟩

def orientation (hq : Function.Injective q) (hl : W.Local q A) (ha : WallSystem A)
    (v : V) (hv : v ∈ W.core q.range) : Orientation ha where
  val := {s | W.realizes q (wall A s) v}
  finite := by
    obtain ⟨S,hs,ht⟩ := hl
    have hi : Function.Injective (fun s : K => q s⁻¹) := hq.comp inv_injective
    apply ((W.finite_hits W.base v hs).preimage hi.injOn).subset
    intro s hn
    by_contra he
    apply hn
    change 1 ∈ wall A s ↔ W.realizes q (wall A s) v
    have e := W.realizes_smul q (A := A) v s⁻¹
    rw [inv_inv] at e
    rw [mem_wall,mul_one,← e]
    symm
    apply W.realizes_iff q (W.core_smul (q.rangeRestrict s⁻¹).property hv) hs ht
    exact fun i hi' => Classical.byContradiction fun h => he ⟨i,hi',h⟩
  valid s t := W.side_meet q hl hv s t

theorem orientation_smul (hq : Function.Injective q) (hl : W.Local q A) (ha : WallSystem A)
    (v : V) (hv : v ∈ W.core q.range) (g : K) :
    W.orientation q hq hl ha (q g • v) (W.core_smul (q.rangeRestrict g).property hv) =
      g • W.orientation q hq hl ha v hv := by
  apply Orientation.ext
  ext s
  rw [Orientation.mem_smul]
  change W.realizes q (wall A s) (q g • v) ↔ W.realizes q (wall A (g⁻¹*s)) v
  rw [W.realizes_smul q,wall_mul]

theorem orientation_base (hq : Function.Injective q) (hl : W.Local q A) (ha : WallSystem A) :
    W.orientation q hq hl ha W.base (W.base_core _) = Orientation.root ha := by
  apply Orientation.ext
  ext s
  exact W.realizes_base q (Local.wall W q hl s)

end Parafree.Almost.World
