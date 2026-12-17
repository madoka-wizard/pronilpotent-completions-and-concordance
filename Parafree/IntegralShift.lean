module

public import Parafree.ShiftInjective

/-!
# Lifting injectivity of t - 1 to the integral abelianization

The free abelian group may have infinite rank. Reduction modulo p shows
that a fixed class is divisible by p. Torsion freeness keeps the quotient
fixed, so iteration and separation by integral coordinates finish the proof.
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {p r : ℕ}

noncomputable def freeAbEquiv (G : Type u) [Group G] [IsFreeGroup G] :
    Ab G ≃+ (IsFreeGroup.Generators G →₀ ℤ) :=
  (IsFreeGroup.toFreeGroup G).abelianizationCongr.toAdditive.trans
    (FreeAbelianGroup.equivFinsupp _)

theorem freeAb_nsmul_injective [IsFreeGroup G] {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun a : Ab G => n • a) := by
  intro a b hab
  have he := congrArg (freeAbEquiv G) (show n • a = n • b from hab)
  rw [map_nsmul, map_nsmul] at he
  exact (freeAbEquiv G).injective (nsmul_right_injective hn he)

theorem freeAb_separated [IsFreeGroup G] (hp : 1 < p) (x : Ab G)
    (h : ∀ n : ℕ, ∃ y : Ab G, p ^ n • y = x) : x = 0 := by
  apply (freeAbEquiv G).injective
  rw [map_zero]
  ext i
  let z := freeAbEquiv G x i
  change z = 0
  by_contra hn
  obtain ⟨y, hy⟩ := h z.natAbs
  have he := congrArg (freeAbEquiv G) hy
  rw [map_nsmul] at he
  have hd : p ^ z.natAbs ∣ z.natAbs := by
    apply Int.natCast_dvd.mp
    refine ⟨freeAbEquiv G y i, ?_⟩
    rw [← nsmul_eq_mul]
    exact DFunLike.congr_fun he.symm i
  exact (Nat.not_le_of_lt (Nat.lt_pow_self hp))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)

namespace Splitting

variable (s : Splitting χ)

noncomputable def integralShift : AddMonoid.End (Ab χ.ker) :=
  MonoidHom.toAdditive (Abelianization.map
    (MulAut.conjNormal (H := χ.ker) s.t).toMonoidHom)

theorem integralShift_ab (x : χ.ker) :
    s.integralShift (ab x) = ab (MulAut.conjNormal s.t x) :=
  congrArg Additive.ofMul (Abelianization.map_of _ _)

theorem reduce_integralShift (x : Ab χ.ker) :
    QuotientAddGroup.mk' (multiples (Ab χ.ker) p) (s.integralShift x) =
    s.shift p (QuotientAddGroup.mk' _ x) := by
  obtain ⟨g, rfl⟩ := ab_surjective x
  rw [s.integralShift_ab]
  exact (conjMod_apply _ _ _).symm

theorem fixed_divisible (hs : Function.Injective (s.shift p - 1 : Module.End (ZMod p) (ModAb χ.ker p))) (x : Ab χ.ker)
    (hx : s.integralShift x = x) : ∃ y : Ab χ.ker, p • y = x := by
  let π := QuotientAddGroup.mk' (multiples (Ab χ.ker) p)
  have he : s.shift p (π x) = π x := (s.reduce_integralShift x).symm.trans (congrArg π hx)
  have hz : π x = 0 := by
    apply hs
    rw [map_zero]
    exact sub_eq_zero.mpr he
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

theorem integralShift_injective_of_mod [IsFreeGroup χ.ker]
    (hp : 1 < p) (hs : Function.Injective (s.shift p - 1 : Module.End (ZMod p) (ModAb χ.ker p))) :
    Function.Injective (s.integralShift - 1 : AddMonoid.End (Ab χ.ker)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : s.integralShift x = x := sub_eq_zero.mp hx
  apply freeAb_separated hp
  intro n
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := s.fixed_divisible hs x he
    have hey : s.integralShift y = y := by
      apply freeAb_nsmul_injective (G := χ.ker) (n := p) (Nat.ne_zero_of_lt hp)
      change p • s.integralShift y = p • y
      rw [← map_nsmul, hy, he]
    obtain ⟨z, hz⟩ := ih y (sub_eq_zero.mpr hey) hey
    exact ⟨z, by rw [pow_succ', mul_smul, hz, hy]⟩

theorem integralShift_injective [Group.FG G] [IsFreeGroup χ.ker]
    (h : CountsPLifts.{u,u} G p r) (hp : p.Prime) (hr : 0 < r) :
    Function.Injective (s.integralShift - 1 : AddMonoid.End (Ab χ.ker)) :=
  s.integralShift_injective_of_mod hp.one_lt (s.shift_injective h hp hr)

end Splitting

theorem IsParafree.integralShift_injective [Nontrivial G] [Group.FG G]
    (h : IsParafree G r) (hp : p.Prime) {a : ℕ} (H : Subgroup G) [H.Normal]
    (hi : H.index = p ^ a) {ψ : H →* Multiplicative ℤ} [IsFreeGroup ψ.ker]
    (s : Splitting ψ) : Function.Injective (s.integralShift - 1 : AddMonoid.End (Ab ψ.ker)) := by
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  exact s.integralShift_injective (h.countsPLifts_normal hp H hi) hp
    (Nat.add_pos_left Nat.one_pos _)

end Parafree
