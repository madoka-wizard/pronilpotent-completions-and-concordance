module

public import Parafree.Basic
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Consequences of the lower central quotient isomorphisms

A single isomorphism at level n supplies a common tuple for *all* targets of
class at most n. In particular two targets and a map between them can be
handled simultaneously, without assuming compatibility of the isomorphisms
between different levels.
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {r n : ℕ}

theorem lowerCentral_le_ker (f : G →* Q) (hQ : lowerCentral Q n = ⊥) :
    lowerCentral G n ≤ f.ker := by
  intro g hg
  have hmap : (lowerCentral G n).map f ≤ lowerCentral Q n := by
    rw [lowerCentral, Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono n le_top
  have h : f g ∈ lowerCentral Q n := hmap (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩)
  rwa [hQ, Subgroup.mem_bot] at h

/-- All assignments of values to the tuple extend uniquely to homomorphisms. -/
def UniversalTuple (x : Fin r → G) (Q : Type v) [Group Q] : Prop :=
  Function.Bijective (fun f : G →* Q => fun i => f (x i))

theorem IsParafree.exists_universalTuple (h : IsParafree G r) (n : ℕ) :
    ∃ x : Fin r → G, ∀ (Q : Type v) [Group Q], lowerCentral Q n = ⊥ →
      UniversalTuple x Q := by
  obtain ⟨e⟩ := h.2 n
  let F := FreeGroup (Fin r)
  let a := QuotientGroup.mk' (lowerCentral G n)
  let b := QuotientGroup.mk' (lowerCentral F n)
  have he : Function.Surjective (fun g => e (a g)) :=
    e.surjective.comp (QuotientGroup.mk'_surjective _)
  choose x hx using fun i : Fin r => he (b (FreeGroup.of i))
  change ∀ i, e (a (x i)) = b (FreeGroup.of i) at hx
  refine ⟨x, fun Q _ hQ => ⟨?_, ?_⟩⟩
  · intro f g hfg
    let l (k : G →* Q) := QuotientGroup.lift (lowerCentral G n) k
      (lowerCentral_le_ker k hQ)
    let L (k : G →* Q) := (l k).comp (e.symm.toMonoidHom.comp b)
    have hL : L f = L g := by
      apply FreeGroup.ext_hom
      intro i
      change l f (e.symm (b (FreeGroup.of i))) = l g (e.symm (b (FreeGroup.of i)))
      rw [← hx i, e.symm_apply_apply]
      exact congrFun hfg i
    apply MonoidHom.ext
    intro z
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (lowerCentral F n) (e (a z))
    change b y = _ at hy
    have hz : l f (e.symm (b y)) = l g (e.symm (b y)) := DFunLike.congr_fun hL y
    rw [hy, e.symm_apply_apply] at hz
    exact hz
  · intro vals
    let k := FreeGroup.lift vals
    let l := QuotientGroup.lift (lowerCentral F n) k (lowerCentral_le_ker k hQ)
    refine ⟨l.comp (e.toMonoidHom.comp a), ?_⟩
    funext i
    change l (e (a (x i))) = vals i
    rw [hx i]
    exact FreeGroup.lift_apply_of

theorem IsParafree.universalTuple_nilpotent (h : IsParafree G r)
    (Q : Type v) [Group Q] [Group.IsNilpotent Q] :
    ∃ x : Fin r → G, UniversalTuple x Q := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent Q)
  obtain ⟨x, hx⟩ := IsParafree.exists_universalTuple.{u, v} h n
  exact ⟨x, hx Q hn⟩

theorem IsParafree.card_hom_nilpotent (h : IsParafree G r)
    (Q : Type v) [Group Q] [Group.IsNilpotent Q] :
    Nat.card (G →* Q) = Nat.card Q ^ r := by
  obtain ⟨x, hx⟩ := h.universalTuple_nilpotent Q
  rw [Nat.card_congr (Equiv.ofBijective _ hx), Nat.card_fun, Nat.card_fin]

theorem IsParafree.abelianization (h : IsParafree G r) :
    Nonempty (Abelianization G ≃* Multiplicative (Fin r → ℤ)) := by
  obtain ⟨e⟩ := h.2 1
  let e' : Abelianization G ≃* Abelianization (FreeGroup (Fin r)) :=
    (QuotientGroup.quotientMulEquivOfEq
      (Subgroup.top_lowerCentralSeries_one (G := G)).symm).trans
      (e.trans (QuotientGroup.quotientMulEquivOfEq Subgroup.top_lowerCentralSeries_one))
  exact ⟨e'.trans (((FreeAbelianGroup.equivFinsupp (Fin r)).trans
    Finsupp.addEquivFunOnFinite).toMultiplicative)⟩

theorem IsParafree.rank_pos [Nontrivial G] (h : IsParafree G r) : 0 < r := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  exact hxy ((subsingleton_of_isParafree_zero h).elim x y)

theorem IsParafree.exists_epimorphism_int [Nontrivial G] (h : IsParafree G r) :
    ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ := by
  obtain ⟨e⟩ := h.abelianization
  let i : Fin r := ⟨0, h.rank_pos⟩
  let π : Multiplicative (Fin r → ℤ) →* Multiplicative ℤ :=
    { toFun := fun f => Multiplicative.ofAdd (f.toAdd i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ : Function.Surjective π :=
    fun z => ⟨Multiplicative.ofAdd (fun _ => z.toAdd), rfl⟩
  exact ⟨π.comp (e.toMonoidHom.comp Abelianization.of),
    hπ.comp (e.surjective.comp (QuotientGroup.mk'_surjective (commutator G)))⟩

/-- A character on a finite-index subgroup obtained by normalizing the image
of a restricted character. Normality of the subgroup is unnecessary. -/
theorem exists_epimorphism_int_of_finiteIndex
    {χ : G →* Multiplicative ℤ} (hχ : Function.Surjective χ)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ ψ : H →* Multiplicative ℤ, Function.Surjective ψ := by
  let f := χ.comp H.subtype
  have hd : f.range.index ∣ H.index := by
    rw [show f = χ.comp H.subtype from rfl, MonoidHom.range_comp, Subgroup.subtype_range]
    exact H.index_map_dvd hχ
  have hi : f.range.index ≠ 0 := ne_zero_of_dvd_ne_zero
    Subgroup.FiniteIndex.index_ne_zero hd
  let _ : Infinite f.range := by
    refine ⟨fun hf => ?_⟩
    have hu := f.range.index_mul_card
    rw [Nat.card_eq_zero_of_infinite (α := Multiplicative ℤ)] at hu
    exact (Nat.mul_ne_zero hi (Nat.ne_of_gt Nat.card_pos)) hu
  let e := (intCyclicMulEquiv (G := f.range)).symm
  exact ⟨e.toMonoidHom.comp f.rangeRestrict, e.surjective.comp f.rangeRestrict_surjective⟩

theorem IsParafree.exists_epimorphism_int_subgroup [Nontrivial G] (h : IsParafree G r)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ := by
  obtain ⟨_, hχ⟩ := h.exists_epimorphism_int
  exact exists_epimorphism_int_of_finiteIndex hχ H

end Parafree
