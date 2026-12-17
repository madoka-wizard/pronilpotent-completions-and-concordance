module

public import Parafree.KernelSeed
import Lean.Elab.Tactic.Omega

/-!
# Generation of the cyclic cover by a finite band and one letter
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {χ : G →* Multiplicative ℤ} {s : Splitting χ} {U : Subgroup χ.ker}
    {X : Type u} [Group X] {f : χ.ker → X} {a d : X} {m : ℕ} {Y : Finset χ.ker}
    {D₀ : Subgroup χ.ker}

def baseMap (s : Splitting χ) (U : Subgroup χ.ker) (m : ℕ) :
    band (action s) U m →* cyclicCover χ m :=
  (intoCover χ m).comp (band (action s) U m).subtype

theorem cover_conjugation (s : Splitting χ) (m : ℕ) (n : ℤ) (x : χ.ker) :
    intoCover χ m ((action s ^ ((m : ℤ)*n)) x) =
      (s.liftPower m)^n * intoCover χ m x * ((s.liftPower m)^n)⁻¹ := by
  apply Subtype.ext
  rw [action_zpow,zpow_mul,zpow_natCast]
  rfl

theorem Seed.covers (h : Seed s U) (hp : 0 < m)
    (J : Subgroup (cyclicCover χ m)) (ht : s.liftPower m ∈ J)
    (hu : ∀ b, baseMap s U m b ∈ J) : J = ⊤ := by
  let L := J.comap (intoCover χ m)
  have he : L = ⊤ := by
    apply h L
    intro b hb n
    let i := n % (m:ℤ)
    have hpos : 0 < (m:ℤ) := by omega
    have hi : 0 ≤ i := Int.emod_nonneg _ hpos.ne'
    have hle : i < m := Int.emod_lt_of_pos _ hpos
    have hmem : (action s ^ i) b ∈ band (action s) U m := by
      rw [← Int.toNat_of_nonneg hi,zpow_natCast]
      exact band_mono _ _ (show i.toNat ≤ m by omega) (pow_in_band hb _ _)
    have hv : intoCover χ m ((action s ^ i) b) ∈ J := hu ⟨_,hmem⟩
    have hde : n = (m:ℤ)*(n/m) + i := by
      rw [add_comm];exact (Int.emod_add_mul_ediv _ _).symm
    change intoCover χ m ((action s ^ n) b) ∈ J
    rw [hde,zpow_add,MulAut.mul_apply,cover_conjugation]
    exact J.mul_mem (J.mul_mem (J.zpow_mem ht _) hv) (J.inv_mem (J.zpow_mem ht _))
  apply top_unique
  intro x _
  obtain ⟨y,n,rfl⟩ := cyclicCover_decompose χ (t := s.liftPower m) (s.height_power m) x
  have hh : y ∈ L := by rw [he];exact Subgroup.mem_top _
  exact J.mul_mem hh (J.zpow_mem ht _)

end Parafree.Coherence
