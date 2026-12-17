module

public import Parafree.PSeries
public import Parafree.Betti

/-!
# The quotient by p-th powers and commutators

For a group satisfying the lifting count, the evaluation kernel agrees
with the product of p-th powers and the commutator subgroup. The index
equals p to the power of the first Betti number.
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {T : Type v} [AddCommGroup T] {p r : ℕ}

theorem mem_evaluateAll_ker {x : G} :
    x ∈ (evaluateAll G p).ker ↔ ∀ f : G →* Cp p, f x = 1 :=
  ⟨fun h f => congrFun (MonoidHom.mem_ker.mp h) f,
    fun h => MonoidHom.mem_ker.mpr (funext h)⟩

theorem mem_evaluateAll_ker_of_dvd {x : G}
    (hx : ∃ a : Ab G, ab x = p • a) : x ∈ (evaluateAll G p).ker := by
  obtain ⟨a, ha⟩ := hx
  apply mem_evaluateAll_ker.mpr
  intro f
  apply Multiplicative.toAdd.injective
  change (f x).toAdd = (0 : ZMod p)
  rw [← abHomEquiv_apply, ha, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

def reduceFree (E : Ab G ≃+ (Fin r → ℤ) × T) (p : ℕ) :
    G →* (Fin r → Cp p) where
  toFun g i := Multiplicative.ofAdd (((E (ab g)).1 i : ℤ) : ZMod p)
  map_one' := by funext i; simp
  map_mul' x y := by funext i; simp

theorem reduceFree_surjective (E : Ab G ≃+ (Fin r → ℤ) × T) :
    Function.Surjective (reduceFree E p) := by
  intro y
  choose v hv using fun i => ZMod.intCast_surjective ((y i).toAdd)
  obtain ⟨g, hg⟩ := ab_surjective (E.symm (v, 0))
  refine ⟨g, ?_⟩
  funext i
  change Multiplicative.ofAdd (((E (ab g)).1 i : ℤ) : ZMod p) = y i
  rw [hg, E.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd (hv i)

theorem reduceFree_ker_dvd [Finite T] (E : Ab G ≃+ (Fin r → ℤ) × T)
    (ht : Function.Injective (fun t : T => p • t))
    {x : G} (hx : x ∈ (reduceFree E p).ker) : ∃ a : Ab G, ab x = p • a := by
  have hd (i : Fin r) : (p : ℤ) ∣ (E (ab x)).1 i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact congrArg Multiplicative.toAdd (congrFun (MonoidHom.mem_ker.mp hx) i)
  choose v hv using hd
  obtain ⟨t, hty⟩ := Finite.surjective_of_injective ht (E (ab x)).2
  refine ⟨E.symm (v, t), E.injective ?_⟩
  rw [map_nsmul, E.apply_symm_apply]
  apply Prod.ext _ hty.symm
  funext i
  change (E (ab x)).1 i = p • v i
  exact (hv i).trans (nsmul_eq_mul _ _).symm

theorem reduceFree_ker [Finite T] (E : Ab G ≃+ (Fin r → ℤ) × T)
    (ht : Function.Injective (fun t : T => p • t)) :
    (reduceFree E p).ker = (evaluateAll G p).ker := by
  apply le_antisymm
  · exact fun _ hx => mem_evaluateAll_ker_of_dvd (reduceFree_ker_dvd E ht hx)
  · intro x hx
    apply MonoidHom.mem_ker.mpr
    funext i
    exact (mem_evaluateAll_ker.mp hx) ((Pi.evalMonoidHom (fun _ => Cp p) i).comp
      (reduceFree E p))

theorem CountsPLifts.mem_ker_iff [Group.FG G] (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) (x : G) :
    x ∈ (evaluateAll G p).ker ↔ ∃ a : Ab G, ab x = p • a := by
  obtain ⟨T, _, _, ht, ⟨E⟩⟩ := h.decomposition hp
  refine ⟨fun hx => reduceFree_ker_dvd E ht ?_, mem_evaluateAll_ker_of_dvd⟩
  rwa [reduceFree_ker E ht]

theorem ab_eq_zero_iff (x : G) : ab x = 0 ↔ x ∈ commutator G := by
  rw [← Abelianization.ker_of G, MonoidHom.mem_ker]
  rfl

theorem CountsPLifts.powers_commutator [Group.FG G] (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) (x : G) :
    x ∈ (evaluateAll G p).ker ↔ ∃ y : G, x * (y ^ p)⁻¹ ∈ commutator G := by
  rw [h.mem_ker_iff hp]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨y, rfl⟩ := ab_surjective a
    refine ⟨y, (ab_eq_zero_iff _).mp ?_⟩
    rw [ab_mul, ab_inv, ab_pow, ha, add_neg_cancel]
  · rintro ⟨y, hy⟩
    rw [← ab_eq_zero_iff, ab_mul, ab_inv, ab_pow, ← sub_eq_add_neg, sub_eq_zero] at hy
    exact ⟨ab y, hy⟩

theorem CountsPLifts.ker_index [Group.FG G] (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) : (evaluateAll G p).ker.index = p ^ r := by
  obtain ⟨T, _, _, ht, ⟨E⟩⟩ := h.decomposition hp
  have hc : Nat.card (Cp p) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  rw [← reduceFree_ker E ht, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (reduceFree_surjective E),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_fun, Nat.card_fin, hc]

end Parafree
