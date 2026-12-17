module

public import Parafree.Characters
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Schreier

/-!
# Free rank and p-torsion of the abelianization
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {p r n : ℕ}

theorem fg_ab [Group.FG G] : AddGroup.FG (Ab G) := by
  let _ : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := Abelianization.of)
      (QuotientGroup.mk'_surjective (commutator G))
  infer_instance

/-- The finite summand can be taken in the bottom universe. -/
theorem ab_decomposition [Group.FG G] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (d : ι → ℕ), (∀ i, d i ≠ 0) ∧
      Nonempty (Ab G ≃+ (Fin n → ℤ) × ((i : ι) → ZMod (d i))) := by
  let _ := fg_ab (G := G)
  obtain ⟨n, ι, hι, q, hq, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Ab G)
  exact ⟨n, ι, hι, fun i => q i ^ e i, fun i => pow_ne_zero _ (hq i).ne_zero,
    ⟨E.trans (Finsupp.addEquivFunOnFinite.prodCongr
      (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (q i ^ e i))).toAddEquiv)⟩⟩

variable {T : Type v} [AddCommGroup T] [Finite T]

theorem finite_summand_torsion (E : Ab G ≃+ (Fin n → ℤ) × T) (t : T) :
    IsOfFinAddOrder (E.symm (0, t)) := by
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨addOrderOf t, addOrderOf_pos _, ?_⟩
  rw [← map_nsmul, Prod.smul_mk, smul_zero, addOrderOf_nsmul_eq_zero]
  exact map_zero _

theorem CountsPLifts.free_rank (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) (E : Ab G ≃+ (Fin n → ℤ) × T) : n = r := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let restrict : (Ab G →+ ZMod p) → ((Fin n → ℤ) →+ ZMod p) := fun f =>
    f.comp (E.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have hr : Function.Bijective restrict := by
    constructor
    · intro f g hfg
      apply AddMonoidHom.ext
      intro x
      obtain ⟨⟨a, t⟩, rfl⟩ := E.symm.surjective x
      have ha : f (E.symm (a, 0)) = g (E.symm (a, 0)) := DFunLike.congr_fun hfg a
      rw [show (a, t) = (a, (0 : T)) + (0, t) by simp, map_add, map_add, map_add, ha,
        h.character_kills_torsion hp f (finite_summand_torsion E t),
        h.character_kills_torsion hp g (finite_summand_torsion E t)]
    · intro φ
      refine ⟨φ.comp ((AddMonoidHom.fst _ _).comp E.toAddMonoidHom), ?_⟩
      apply AddMonoidHom.ext
      intro a
      change φ (E (E.symm (a, 0))).1 = φ a
      rw [E.apply_symm_apply]
  let e : FreeAbelianGroup (Fin n) ≃+ (Fin n → ℤ) :=
    (FreeAbelianGroup.equivFinsupp _).trans Finsupp.addEquivFunOnFinite
  let u : (Fin n → ZMod p) ≃ (G →* Multiplicative (ZMod p)) :=
    FreeAbelianGroup.lift.trans <| e.addMonoidHomCongrLeft.toEquiv.trans <|
      (Equiv.ofBijective restrict hr).symm.trans (abHomEquiv _ _).symm
  have hc := Nat.card_congr u
  have h₁ := h.card_characters hp 1
  rw [pow_one] at h₁
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, h₁] at hc
  exact Nat.pow_right_injective hp.two_le hc

theorem CountsPLifts.no_p_factors (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) {ι : Type} [Fintype ι] {d : ι → ℕ} (hd : ∀ i, d i ≠ 0)
    (E : Ab G ≃+ (Fin n → ℤ) × ((i : ι) → ZMod (d i))) (i : ι) : ¬ p ∣ d i := by
  classical
  intro hi
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : ∀ j, NeZero (d j) := fun j => ⟨hd j⟩
  let t : (j : ι) → ZMod (d j) := Pi.single i 1
  let π := ZMod.castHom hi (ZMod p)
  let f : Ab G →+ ZMod p := π.toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom (fun j => ZMod (d j)) i).comp
      ((AddMonoidHom.snd _ _).comp E.toAddMonoidHom))
  have hz := h.character_kills_torsion hp f (finite_summand_torsion E t)
  change π ((E (E.symm (0, t))).2 i) = 0 at hz
  rw [E.apply_symm_apply] at hz
  change π (t i) = 0 at hz
  rw [show t i = 1 from Pi.single_eq_same i _, map_one] at hz
  exact one_ne_zero hz

/-- A decomposition of the abelianization into the predicted free part and a
finite group on which multiplication by p is injective. -/
theorem CountsPLifts.decomposition [Group.FG G] (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Function.Injective (fun t : T => p • t) ∧
      Nonempty (Ab G ≃+ (Fin r → ℤ) × T) := by
  obtain ⟨n, ι, hι, d, hd, ⟨E⟩⟩ := ab_decomposition (G := G)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  have hr := h.free_rank hp E
  subst n
  refine ⟨(i : ι) → ZMod (d i), inferInstance, inferInstance, ?_, ⟨E⟩⟩
  intro x y he
  funext i
  have hunit := (ZMod.isUnit_iff_coprime p (d i)).mpr
    (hp.coprime_iff_not_dvd.mpr (h.no_p_factors hp hd E i))
  have hi : p • x i = p • y i := congrFun he i
  rw [nsmul_eq_mul, nsmul_eq_mul] at hi
  exact hunit.mul_left_cancel hi

theorem CountsPLifts.no_p_torsion [Group.FG G] (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) : Function.Injective (fun a : Ab G => p • a) := by
  obtain ⟨T, _, _, ht, ⟨E⟩⟩ := h.decomposition hp
  intro a b hab
  change p • a = p • b at hab
  have he : p • E a = p • E b := by rw [← map_nsmul, ← map_nsmul, hab]
  apply E.injective
  exact Prod.ext (nsmul_right_injective hp.ne_zero (congrArg Prod.fst he))
    (ht (congrArg Prod.snd he))

end Parafree
