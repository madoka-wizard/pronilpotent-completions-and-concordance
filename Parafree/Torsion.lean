module

public import Parafree.FreeCase
public import Parafree.AffineTree
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion freeness from two coprime covers

Once the covering theorem is available, no residual hypothesis is
needed for this step of consequence B.
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G]

theorem noFiniteSubgroups_free [IsFreeGroup G] : NoFiniteSubgroups G := by
  intro S hS
  have hs : Subsingleton S := by
    rcases subsingleton_or_nontrivial S with h | h
    · exact h
    obtain ⟨H, _, _, χ, hχ, _⟩ := hasFreeKernelCover_of_free (G := S) 2
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite (Multiplicative ℤ))
      (Finite.of_surjective χ hχ)).elim
  exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
    congrArg Subtype.val (hs.elim (⟨x,hx⟩ : S) 1)

theorem noFiniteSubgroups_of_free_kernel {χ : G →* Multiplicative ℤ}
    [IsFreeGroup χ.ker] : NoFiniteSubgroups G := by
  intro S hS
  let T := S.comap χ.ker.subtype
  let f (z : T) : S := ⟨z.val.val, z.property⟩
  let _ : Finite T := Finite.of_injective f
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) h)))
  have ht := noFiniteSubgroups_free T inferInstance
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hxk : x ∈ χ.ker := by
    have he : x ^ Nat.card S = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : S)))
    have hh := congrArg (fun z => (χ z).toAdd) he
    simp only [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul] at hh
    exact MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective
      ((mul_eq_zero.mp hh).resolve_left (Int.ofNat_ne_zero.mpr Nat.card_pos.ne')))
  have hm : (⟨x,hxk⟩ : χ.ker) ∈ T := hx
  rw [ht, Subgroup.mem_bot] at hm
  exact congrArg Subtype.val hm

theorem finite_card_dvd_cover {p : ℕ} (hc : HasFreeKernelCover G p) (S : Subgroup G)
    [Finite S] : ∃ a : ℕ, Nat.card S ∣ p ^ a := by
  obtain ⟨H, hn, ⟨a,ha⟩, χ, _, hk⟩ := hc
  refine ⟨a, ha ▸ ?_⟩
  let T := S.comap H.subtype
  let f (z : T) : S := ⟨z.val.val, z.property⟩
  let _ : Finite T := Finite.of_injective f
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) h)))
  have ht := noFiniteSubgroups_of_free_kernel (χ := χ) T inferInstance
  apply Subgroup.card_dvd_of_injective ((QuotientGroup.mk' H).comp S.subtype)
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hH : x.val ∈ H := QuotientGroup.eq_one_iff _ |>.mp hx
  have hm : (⟨x.val,hH⟩ : H) ∈ T := x.property
  rw [ht, Subgroup.mem_bot] at hm
  exact Subtype.ext (congrArg (fun y : H => y.val) hm)

theorem noFiniteSubgroups_of_covers (h₂ : HasFreeKernelCover G 2)
    (h₃ : HasFreeKernelCover G 3) : NoFiniteSubgroups G := by
  intro S hS
  obtain ⟨a,ha⟩ := finite_card_dvd_cover h₂ S
  obtain ⟨b,hb⟩ := finite_card_dvd_cover h₃ S
  have hc : Nat.Coprime (2^a) (3^b) := ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
  have he : Nat.card S = 1 := Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  have hs := (Nat.card_eq_one_iff_unique.mp he).1
  exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
    congrArg Subtype.val (hs.elim (⟨x,hx⟩ : S) 1)

end Parafree
