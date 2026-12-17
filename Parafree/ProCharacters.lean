module

public import Parafree.ProLift
public import Parafree.RationalKernel
import Lean.Elab.Tactic.Omega

/-!
# Continuous characters, saturation and an integral coordinate system
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

variable {e : G →* P α}

def testKernel (e : G →* P α) (p m : ℕ) : Subgroup G :=
  ⨅ f : {f : G →* Cp m // Small p e f}, f.val.ker

def fullKernel (e : G →* P α) (p : ℕ) : Subgroup G :=
  ⨅ n, testKernel e p (p^n)

instance (e : G →* P α) (p m : ℕ) : (testKernel e p m).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

instance (e : G →* P α) (p : ℕ) : (fullKernel e p).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

theorem mem_testKernel {x : G} {m : ℕ} : x ∈ testKernel e p m ↔
    ∀ f : G →* Cp m, Small p e f → f x = 1 := by
  rw [testKernel,Subgroup.mem_iInf]
  exact ⟨fun h f hf => h ⟨f,hf⟩,fun h f => h f.val f.property⟩

theorem mem_fullKernel {x : G} : x ∈ fullKernel e p ↔
    ∀ n : ℕ, ∀ f : G →* Cp (p^n), Small p e f → f x = 1 := by
  simp only [fullKernel,Subgroup.mem_iInf,mem_testKernel]

theorem full_le_test (e : G →* P α) (p : ℕ) : fullKernel e p ≤ testKernel e p p := by
  have h : fullKernel e p ≤ testKernel e p (p^1) := iInf_le _ 1
  rwa [pow_one] at h

theorem open_testKernel [Group.FG G] (e : G →* P α) (p m : ℕ) [NeZero m] :
    OpenAt p e (testKernel e p m) := by
  let _ : Finite (G →* Cp m) := finite_hom_of_fg
  exact open_iInf fun f => f.property

theorem closed_fullKernel [Group.FG G] (hp : p.Prime) (e : G →* P α) :
    ClosedAt p e (fullKernel e p) := by
  intro x hx
  rw [fullKernel,Subgroup.mem_iInf] at hx
  obtain ⟨n,hn⟩ := not_forall.mp hx
  let _ : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact ⟨_,open_testKernel e p (p^n),iInf_le _ n,hn⟩

theorem cp_group (p n : ℕ) : IsPGroup p (Cp (p^n)) :=
  IsPGroup.of_card ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _))

theorem full_root_p (hp : p.Prime) {x : G} (hx : x^p ∈ fullKernel e p) :
    x ∈ fullKernel e p := by
  rw [mem_fullKernel] at hx ⊢
  intro k f hf
  let _ : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d : p^k ∣ p^(k+1) := pow_dvd_pow p (Nat.le_succ k)
  let r := ZMod.castHom d (ZMod (p^k))
  let π := AddMonoidHom.toMultiplicative r.toAddMonoidHom
  have hs : Function.Surjective π := by
    intro y
    obtain ⟨v,hv⟩ := ZMod.castHom_surjective d y.toAdd
    exact ⟨Multiplicative.ofAdd v,congrArg Multiplicative.ofAdd hv⟩
  obtain ⟨l,hl,he⟩ := hf.lift hp (cp_group p (k+1)) π hs
  have hm := hx _ l hl
  rw [map_pow] at hm
  let z := (l x).toAdd
  have hz : p • z = 0 := (toAdd_pow (l x) p).symm.trans (congrArg Multiplicative.toAdd hm)
  rw [nsmul_eq_mul,← ZMod.natCast_zmod_val z,← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at hz
  rw [← he]
  apply Multiplicative.toAdd.injective
  change r z = 0
  rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hp.pos (dvd_trans (dvd_of_eq (pow_succ' p k).symm) hz)

theorem full_root (hp : p.Prime) {x : G} {n : ℕ} (hn : 0 < n)
    (hx : x^n ∈ fullKernel e p) : x ∈ fullKernel e p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      rw [mul_comm,pow_mul] at hx
      exact ih m (by have := Nat.mul_le_mul_right m hp.two_le; omega) hm (full_root_p hp hx)
    rw [mem_fullKernel] at hx ⊢
    intro k f hf
    apply ((cp_group p k).powEquiv (hp.coprime_iff_not_dvd.mpr hd)).injective
    rw [IsPGroup.powEquiv_apply,IsPGroup.powEquiv_apply,one_pow,← map_pow]
    exact hx k f hf

theorem full_abelian (e : G →* P α) (p : ℕ) :
    IsMulCommutative (G ⧸ fullKernel e p) := by
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
  rw [commutator,Subgroup.commutator_le]
  intro x _ y _
  rw [mem_fullKernel]
  intro n f _
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem full_free [Group.FG G] (hp : p.Prime) (e : G →* P α) :
    ∃ r : ℕ, Nonempty ((G ⧸ fullKernel e p) ≃* Multiplicative (Fin r → ℤ)) := by
  let Y := G ⧸ fullKernel e p
  have hc : commutator Y = ⊥ := (commutator_eq_bot_iff _).mpr (full_abelian e p)
  have ht : rationalKernel Y = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro y hy
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((mem_rationalKernel_iff_torsion y).mp hy)
    rw [← ab_pow,ab_eq_zero_iff,hc,Subgroup.mem_bot] at he
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (fullKernel e p) y
    rw [← hx,← map_pow] at he
    rw [← hx]
    exact (QuotientGroup.eq_one_iff _).mpr (full_root hp hn ((QuotientGroup.eq_one_iff _).mp he))
  obtain ⟨n,ι,hι,d,hd,⟨E⟩⟩ := ab_decomposition (G := Y)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  exact ⟨n,⟨MulEquiv.ofBijective (freeProjection E)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp ((freeProjection_ker E).trans ht),freeProjection_surjective E⟩⟩⟩

end Parafree.Pro
