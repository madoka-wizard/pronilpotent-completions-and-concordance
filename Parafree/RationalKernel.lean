module

public import Parafree.PFrattini

/-!
# The kernel of rational abelianization
-/

@[expose] public section

namespace Parafree

open TensorProduct

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p r : ℕ}

noncomputable def rationalAb (G : Type u) [Group G] :
    G →* Multiplicative (ℚ ⊗[ℤ] Ab G) :=
  (abHomEquiv _ _).symm ((TensorProduct.mk ℤ ℚ (Ab G)) 1).toAddMonoidHom

noncomputable abbrev rationalKernel (G : Type u) [Group G] := (rationalAb G).ker

theorem mem_rationalKernel (x : G) :
    x ∈ rationalKernel G ↔ (1 : ℚ) ⊗ₜ[ℤ] ab x = 0 := by
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff, rationalAb,
    abHomEquiv_symm_apply]
  rfl

theorem rationalKernel_functorial (f : G →* Q) :
    rationalKernel G ≤ (rationalKernel Q).comap f := by
  intro x hx
  apply (mem_rationalKernel (f x)).mpr
  let l := (MonoidHom.toAdditive (Abelianization.map f)).toIntLinearMap
  have hh := congrArg (l.baseChange ℚ) ((mem_rationalKernel x).mp hx)
  rw [LinearMap.baseChange_tmul, map_zero] at hh
  have he : l (ab x) = ab (f x) := congrArg Additive.ofMul (Abelianization.map_of f x)
  rwa [he] at hh

instance rationalKernel_characteristic (G : Type u) [Group G] :
    (rationalKernel G).Characteristic :=
  Subgroup.characteristic_iff_le_comap.mpr fun e => rationalKernel_functorial e.toMonoidHom

theorem int_character_zero_of_rationalKernel {x : G} (hx : x ∈ rationalKernel G)
    (f : Ab G →+ ℤ) : f (ab x) = 0 := by
  have h := congrArg (f.toIntLinearMap.baseChange ℚ) ((mem_rationalKernel _).mp hx)
  rw [LinearMap.baseChange_tmul, map_zero] at h
  have h' := congrArg (TensorProduct.rid ℤ ℚ) h
  rw [rid_tmul, map_zero, zsmul_eq_mul, mul_one, Int.cast_eq_zero] at h'
  exact h'

variable {T : Type v} [AddCommGroup T]

def freeProjection (E : Ab G ≃+ (Fin r → ℤ) × T) :
    G →* Multiplicative (Fin r → ℤ) :=
  (abHomEquiv G _).symm ((AddMonoidHom.fst _ _).comp E.toAddMonoidHom)

@[simp] theorem freeProjection_apply (E : Ab G ≃+ (Fin r → ℤ) × T) (x : G) :
    (freeProjection E x).toAdd = (E (ab x)).1 := by
  rw [freeProjection, abHomEquiv_symm_apply]
  rfl

theorem freeProjection_surjective (E : Ab G ≃+ (Fin r → ℤ) × T) :
    Function.Surjective (freeProjection E) := by
  intro y
  obtain ⟨x, hx⟩ := ab_surjective (E.symm (y.toAdd, 0))
  refine ⟨x, Multiplicative.toAdd.injective ?_⟩
  rw [freeProjection_apply, hx, E.apply_symm_apply]

theorem freeProjection_dies (E : Ab G ≃+ (Fin r → ℤ) × T)
    {x : G} (hx : x ∈ rationalKernel G) : (E (ab x)).1 = 0 := by
  funext i
  exact int_character_zero_of_rationalKernel hx
    ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp
      ((AddMonoidHom.fst _ _).comp E.toAddMonoidHom))

theorem mem_rationalKernel_iff_torsion [Group.FG G] (x : G) :
    x ∈ rationalKernel G ↔ IsOfFinAddOrder (ab x) := by
  refine ⟨fun hx => ?_, fun h => (mem_rationalKernel x).mpr (rational_tmul_torsion _ _ h)⟩
  obtain ⟨n, ι, hι, d, hd, ⟨E⟩⟩ := ab_decomposition (G := G)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  have ht := finite_summand_torsion E (E (ab x)).2
  rw [← freeProjection_dies E hx, Prod.mk.eta, E.symm_apply_apply] at ht
  exact ht

theorem freeProjection_ker [Finite T] (E : Ab G ≃+ (Fin r → ℤ) × T) :
    (freeProjection E).ker = rationalKernel G := by
  apply le_antisymm
  · intro x hx
    have hz : (E (ab x)).1 = 0 :=
      (freeProjection_apply E x).symm.trans (congrArg Multiplicative.toAdd
        (MonoidHom.mem_ker.mp hx))
    have ht := finite_summand_torsion E (E (ab x)).2
    rw [← hz, Prod.mk.eta, E.symm_apply_apply] at ht
    exact (mem_rationalKernel _).mpr (rational_tmul_torsion _ _ ht)
  · intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    rw [freeProjection_apply, freeProjection_dies E hx]
    rfl

theorem CountsPLifts.rationalQuotient [Group.FG G]
    (h : CountsPLifts.{u,0} G p r) (hp : p.Prime) :
    Nonempty ((G ⧸ rationalKernel G) ≃* Multiplicative (Fin r → ℤ)) := by
  obtain ⟨T, _, _, _, ⟨E⟩⟩ := h.decomposition hp
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (freeProjection_ker E).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (freeProjection_surjective E))⟩

theorem CountsPLifts.rationalKernel_le [Group.FG G]
    (h : CountsPLifts.{u,0} G p r) (hp : p.Prime) :
    rationalKernel G ≤ (evaluateAll G p).ker := by
  intro x hx
  apply mem_evaluateAll_ker.mpr
  intro f
  apply Multiplicative.toAdd.injective
  change (f x).toAdd = (0 : ZMod p)
  rw [← abHomEquiv_apply]
  exact h.character_kills_torsion hp _ ((mem_rationalKernel_iff_torsion _).mp hx)

end Parafree
