module

public import Parafree.SchreierRank

/-!
# Torsion and characters

Lift a mod-p character through a sufficiently large cyclic p-group.
The lift sends a torsion element to a nonunit of that residue ring,
hence the original character kills it.
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {p r n : ℕ}

abbrev Ab (G : Type u) [Group G] := Additive (Abelianization G)

/-- Write the abelianization map additively. -/
def ab (g : G) : Ab G := Additive.ofMul (Abelianization.of g)

@[simp] theorem ab_one : ab (1 : G) = 0 := by simp [ab]
@[simp] theorem ab_mul (x y : G) : ab (x * y) = ab x + ab y := by simp [ab]
@[simp] theorem ab_inv (x : G) : ab x⁻¹ = -ab x := by simp [ab]
@[simp] theorem ab_pow (x : G) (n : ℕ) : ab (x ^ n) = n • ab x := by simp [ab]

theorem ab_surjective : Function.Surjective (ab : G → Ab G) := by
  intro x
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (commutator G) x.toMul
  exact ⟨y, congrArg Additive.ofMul hy⟩

def abHomEquiv (G : Type u) [Group G] (A : Type v) [AddCommGroup A] :
    (G →* Multiplicative A) ≃ (Ab G →+ A) :=
  Abelianization.lift.trans MonoidHom.toAdditiveLeft

@[simp] theorem abHomEquiv_apply {A : Type v} [AddCommGroup A]
    (f : G →* Multiplicative A) (g : G) :
    abHomEquiv G A f (ab g) = (f g).toAdd := by
  exact congrArg Multiplicative.toAdd (Abelianization.lift_apply_of f g)

@[simp] theorem abHomEquiv_symm_apply {A : Type v} [AddCommGroup A]
    (f : Ab G →+ A) (g : G) :
    ((abHomEquiv G A).symm f g).toAdd = f (ab g) := by
  rw [← abHomEquiv_apply, Equiv.apply_symm_apply]

theorem CountsPLifts.lift_character (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) (hn : 0 < n) (f : Ab G →+ ZMod p) :
    ∃ F : Ab G →+ ZMod (p ^ n),
      ∀ x, ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) (F x) = f x := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  let π' := AddMonoidHom.toMultiplicative π.toAddMonoidHom
  have hπ : Function.Surjective π' := by
    intro x
    obtain ⟨y, hy⟩ := ZMod.castHom_surjective (dvd_pow_self p hn.ne') x.toAdd
    exact ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd hy⟩
  have hQ (m : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ m))) :=
    IsPGroup.of_card ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _))
  have hB : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card
    (n := 1) ((Nat.card_congr Multiplicative.toAdd).trans ((Nat.card_zmod p).trans (pow_one p).symm))
  obtain ⟨F, hF⟩ := h.exists_lift (hQ n) hB π' hπ ((abHomEquiv G _).symm f)
  refine ⟨abHomEquiv G _ F, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := ab_surjective x
  rw [abHomEquiv_apply, ← abHomEquiv_symm_apply]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hF g)

theorem zmod_reduction_eq_zero_of_smul (hp : p.Prime) (hn : 0 < n)
    (z : ZMod (p ^ n)) (hz : n • z = 0) :
    ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) z = 0 := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra h
  have hnd : ¬ p ∣ z.val := by
    intro hd
    apply h
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hd
  have hu : IsUnit z := by
    have hu := (ZMod.isUnit_iff_coprime z.val (p ^ n)).mpr
      ((Nat.coprime_pow_right_iff hn _ _).mpr (hp.coprime_iff_not_dvd.mpr hnd).symm)
    rwa [ZMod.natCast_zmod_val] at hu
  rw [nsmul_eq_mul, hu.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at hz
  exact (not_le_of_gt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le n)))
    (Nat.le_of_dvd hn hz)

theorem CountsPLifts.character_kills_torsion (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) (f : Ab G →+ ZMod p) {x : Ab G} (hx : IsOfFinAddOrder x) :
    f x = 0 := by
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨F, hF⟩ := h.lift_character hp hn f
  rw [← hF]
  exact zmod_reduction_eq_zero_of_smul hp hn _ (by rw [← map_nsmul, hx, map_zero])

end Parafree
