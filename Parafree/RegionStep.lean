module

public import Parafree.Regions
import Lean.Elab.Tactic.Omega

/-!
# Reaching a configuration by one block at a time
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {a b c : K}


def outside (H : Subgroup G) (x : V) (a : K) :=
  {i | i ∉ W.block q H a ∧ W.atCoord x i ≠ W.atCoord (q a • W.base) i}

theorem finite_outside (H : Subgroup G) (x : V) (a : K) : (W.outside q H x a).Finite :=
  (W.finite _ _).subset fun _ h => h.2

variable {W q}

theorem Fits.active_of_change (hx : W.Fits q H x) (hy : W.Fits q H y)
    (hi : i ∈ W.changes x y) : i ∈ W.active q.range :=
  Classical.byContradiction fun h => hi ((hx.1 _ h).trans (hy.1 _ h).symm)

theorem Arranged.outside_lt (R : W.Arranged q H) (hx : W.Fits q H x)
    {j : I} (hj : j ∈ W.outside q H x a) (hb : j ∈ W.block q H b) :
    W.outside q H x b ⊂ W.outside q H x a := by
  refine ⟨?_,fun h => (h hj).1 hb⟩
  rintro k ⟨hkb,hne⟩
  have ha : k ∉ W.block q H a := by
    intro hk
    have hab : (q a)⁻¹ * q b ∉ H := fun e => hkb (W.block_same q e ▸ hk)
    exact hj.2 ((hx.2 _ _ hab _ hk _ hb).resolve_left hne)
  refine ⟨ha,?_⟩
  have hact := hx.active_of_change (R.anchor b) (i := k) hne
  obtain ⟨c,hc⟩ := R.cover k hact
  have hcb : (q c)⁻¹ * q b ∉ H := fun e => hkb (W.block_same q e ▸ hc)
  have he := (hx.2 _ _ hcb _ hc _ hb).resolve_left hne
  have hf := (R.anchor a).2 _ _ hcb _ hc _ hb
  exact fun eq => hne (eq.trans (hf.resolve_right fun h => hj.2 (he.trans h.symm)))

theorem Arranged.available (R : W.Arranged q H) (hx : W.Fits q H x)
    (hy : W.Fits q H y) (hne : x ≠ y) :
    ∃ (a : K) (i : I), i ∈ W.block q H a ∧ i ∈ W.changes x y ∧ x ∈ W.region q H a := by
  classical
  let P (n : ℕ) := ∃ (a : K) (i : I), i ∈ W.block q H a ∧ i ∈ W.changes x y ∧
    (W.outside q H x a).ncard = n
  have hs : ∃ n, P n := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show W.atCoord x ≠ W.atCoord y from fun e => hne (W.inj e))
    obtain ⟨a,ha⟩ := R.cover i (hx.active_of_change hy hi)
    exact ⟨_,a,i,ha,hi,rfl⟩
  obtain ⟨a,i,ha,hi,he⟩ := Nat.find_spec hs
  refine ⟨a,i,ha,hi,?_⟩
  intro j hj
  by_contra hn
  have hm : j ∈ W.outside q H x a := ⟨hj,hn⟩
  obtain ⟨b,hb⟩ := R.cover j (hx.active_of_change (R.anchor a) hn)
  have h₀ : (q a)⁻¹ * q b ∉ H := fun e => hj ((W.block_same q e).symm ▸ hb)
  have hx' := (hx.2 _ _ h₀ _ ha _ hb).resolve_right hn
  have hy' := (hy.2 _ _ h₀ _ ha _ hb).resolve_left (fun e => hi (hx'.trans e.symm))
  have hl := Set.ncard_lt_ncard (R.outside_lt hx hm hb) (W.finite_outside q H x a)
  exact Nat.find_min hs (hl.trans_eq he) ⟨b,j,hb,fun h => hn (h.trans hy'),rfl⟩

theorem Arranged.advance (R : W.Arranged q H) (hx : W.Fits q H x)
    (hy : W.Fits q H y) (hne : x ≠ y) :
    ∃ (a : K) (z : V), x ∈ W.region q H a ∧ z ∈ W.region q H a ∧
      (W.changes z y).ncard < (W.changes x y).ncard := by
  classical
  obtain ⟨a,i,ha,hi,hx'⟩ := R.available hx hy hne
  let f (k : I) := if k ∈ W.block q H a then W.atCoord y k else W.atCoord x k
  have hf : {k | f k ≠ W.atCoord W.base k}.Finite := by
    apply ((W.finite y W.base).union (W.finite x W.base)).subset
    intro k hk
    change f k ≠ _ at hk
    unfold f at hk
    split at hk
    · exact Or.inl hk
    exact Or.inr hk
  obtain ⟨z,hz⟩ := W.realize f hf
  refine ⟨a,z,hx',?_,Set.ncard_lt_ncard ?_ (W.finite _ _)⟩
  · intro j hj
    rw [hz]
    simpa [f,hj] using hx' j hj
  · refine ⟨?_,fun h => h hi (by simp [hz,f,ha])⟩
    intro j hj
    change W.atCoord z j ≠ W.atCoord y j at hj
    rw [hz] at hj
    unfold f at hj
    split at hj
    · exact False.elim (hj rfl)
    exact hj

end Parafree.Almost.World
