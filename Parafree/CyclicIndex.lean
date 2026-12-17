module

public import Parafree.Chain

/-!
# Cyclic covers and the infinite rank of any kernel

For a fixed surjection to the integers, maps on a cyclic cover are determined
by their restriction to the kernel and their value on a single element.
The finite lifting formula forces the kernel to have infinitely many mod-p
characters. This does not require the kernel to be free.
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p r q : ℕ}

theorem finite_hom_of_fg [Group.FG G] [Finite Q] : Finite (G →* Q) := by
  obtain ⟨S, hS, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp
    (inferInstance : Group.FG G)
  let _ : Finite S := hS.to_subtype
  let eval (f : G →* Q) (s : S) := f (π (FreeGroup.of s))
  apply Finite.of_injective eval
  intro f g h
  have he : f.comp π = g.comp π := FreeGroup.ext_hom _ _ (fun s => congrFun h s)
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := hπ x
  exact DFunLike.congr_fun he y

variable (χ : G →* Multiplicative ℤ)

def cyclicReduction (q : ℕ) : G →* Cp q :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod q))).comp χ

abbrev cyclicCover (q : ℕ) := (cyclicReduction χ q).ker

theorem mem_cyclicCover (x : G) :
    x ∈ cyclicCover χ q ↔ (q : ℤ) ∣ (χ x).toAdd := by
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem cyclicReduction_surjective (hχ : Function.Surjective χ) (q : ℕ) :
    Function.Surjective (cyclicReduction χ q) := by
  intro z
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective z.toAdd
  obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd n)
  refine ⟨g, Multiplicative.toAdd.injective ?_⟩
  change (((χ g).toAdd : ℤ) : ZMod q) = z.toAdd
  rw [hg]
  exact hn

theorem cyclicCover_index (hχ : Function.Surjective χ) (q : ℕ) :
    (cyclicCover χ q).index = q := by
  rw [cyclicCover, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (cyclicReduction_surjective χ hχ q),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem ker_le_cyclicCover (q : ℕ) : χ.ker ≤ cyclicCover χ q := by
  intro x hx
  rw [mem_cyclicCover, MonoidHom.mem_ker.mp hx]
  exact dvd_zero _

def intoCover (q : ℕ) : χ.ker →* cyclicCover χ q :=
  Subgroup.inclusion (ker_le_cyclicCover χ q)

theorem cyclicCover_decompose {t : cyclicCover χ q}
    (ht : (χ t).toAdd = (q : ℤ)) (x : cyclicCover χ q) :
    ∃ (y : χ.ker) (n : ℤ), x = intoCover χ q y * t ^ n := by
  obtain ⟨n, hn⟩ := (mem_cyclicCover χ x.val).mp x.property
  have hpow : χ (t.val ^ n) = χ x := by
    apply Multiplicative.toAdd.injective
    rw [map_zpow, toAdd_zpow, ht, hn, zsmul_eq_mul, Int.cast_id, mul_comm]
  have hy : x.val * (t.val ^ n)⁻¹ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpow, mul_inv_cancel]
  exact ⟨⟨_, hy⟩, n, Subtype.ext (inv_mul_cancel_right x.val (t.val ^ n)).symm⟩

theorem cyclicCover_hom_bound (hχ : Function.Surjective χ) (q : ℕ)
    (Q : Type v) [Group Q] [Finite Q] [Finite (χ.ker →* Q)] :
    Nat.card (cyclicCover χ q →* Q) ≤ Nat.card ((χ.ker →* Q) × Q) := by
  obtain ⟨s, hs⟩ := hχ (Multiplicative.ofAdd (q : ℤ))
  let t : cyclicCover χ q := ⟨s, (mem_cyclicCover χ s).mpr (by rw [hs]; exact dvd_refl _)⟩
  have ht : (χ t).toAdd = (q : ℤ) := congrArg Multiplicative.toAdd hs
  let v (f : cyclicCover χ q →* Q) := (f.comp (intoCover χ q), f t)
  apply Nat.card_le_card_of_injective v
  intro f g he
  have hk (y : χ.ker) : f (intoCover χ q y) = g (intoCover χ q y) :=
    DFunLike.congr_fun (congrArg Prod.fst he) y
  have he' : f t = g t := congrArg Prod.snd he
  apply MonoidHom.ext
  intro x
  obtain ⟨y, n, rfl⟩ := cyclicCover_decompose χ ht x
  rw [map_mul, map_mul, map_zpow, map_zpow, hk, he']

theorem CountsPLifts.infinite_kernel_characters (h : CountsPLifts.{u,u} G p r)
    (hp : p.Prime) (hr : 1 < r) (hχ : Function.Surjective χ) :
    Infinite (χ.ker →* Cp p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hfin => ?_⟩
  let n := Nat.card ((χ.ker →* Cp p) × Cp p)
  let H := cyclicCover χ (p ^ n)
  have hi : H.index = p ^ n := cyclicCover_index χ hχ _
  have hb : Nat.card (H →* Cp p) ≤ n := cyclicCover_hom_bound χ hχ _ _
  have hH := CountsPLifts.normal.{u,0} h hp (Nat.zero_lt_of_lt hr) H hi
  have hc : Nat.card (Cp p) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  have hCp : IsPGroup p (Cp p) := IsPGroup.of_card (n := 1) (hc.trans (pow_one p).symm)
  rw [hH.card_hom _ hCp, hc, hi] at hb
  have hu : n < p ^ n := Nat.lt_pow_self hp.one_lt
  have hm : p ^ n ≤ p ^ n * (r - 1) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hr)
  have hk : 1 + p ^ n * (r - 1) < p ^ (1 + p ^ n * (r - 1)) := Nat.lt_pow_self hp.one_lt
  omega

theorem CountsPLifts.kernel_not_fg (h : CountsPLifts.{u,u} G p r)
    (hp : p.Prime) (hr : 1 < r) (hχ : Function.Surjective χ) :
    ¬ Group.FG χ.ker := by
  intro hfg
  let _ : Fact p.Prime := ⟨hp⟩
  exact (h.infinite_kernel_characters χ hp hr hχ).not_finite finite_hom_of_fg

theorem IsParafree.kernel_not_fg [Nontrivial G] (h : IsParafree G r)
    (hr : 1 < r) (hp : p.Prime) {a : ℕ} (H : Subgroup G) [H.Normal]
    (hi : H.index = p ^ a) (ψ : H →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    ¬ Group.FG ψ.ker := by
  have hpH : 1 < 1 + H.index * (r - 1) := by
    rw [hi]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.sub_pos_of_lt hr))
  exact (h.countsPLifts_normal hp H hi).kernel_not_fg ψ hp hpH hψ

end Parafree
