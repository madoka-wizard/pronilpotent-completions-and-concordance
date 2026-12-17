module

public import Parafree.HmlAdicRigid
public import Parafree.HmlAdicFree
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The additive group of p-adic integers as a limit of cyclic quotients
-/

noncomputable section

namespace Parafree.Adic

open Fractions Pro.Homology.Revised.Genus

variable {F G : Type} [Group F] [Tests F] [Group G] {p : ℕ} {e : G →* F}

def residues (p : ℕ) : AddSubgroup ((n : ℕ) → ZMod (p^n)) where
  carrier := {z | ∀ i j (h : i ≤ j),
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p^i)) (z j) = z i}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' {x y} hx hy i j h := by
    change ZMod.castHom _ (ZMod (p^i)) (x j + y j) = x i + y i
    rw [map_add,hx _ _ h,hy _ _ h]
  neg_mem' {x} hx i j h := by
    change ZMod.castHom _ (ZMod (p^i)) (-(x j)) = -(x i)
    rw [map_neg,hx _ _ h]

abbrev Zp (p : ℕ) := ↥(residues p)

def red (p n : ℕ) : Zp p →+ ZMod (p^n) where
  toFun z := z.val n
  map_zero' := rfl
  map_add' _ _ := rfl

def diagonal (p : ℕ) : ℤ →+ Zp p where
  toFun a := ⟨fun _ => (a : ZMod _),fun _ _ _ => map_intCast _ a⟩
  map_zero' := Subtype.ext (funext fun _ => Int.cast_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => Int.cast_add _ _)

theorem red_onto (p n : ℕ) : Function.Surjective (red p n) := by
  intro x
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective x
  exact ⟨diagonal p i,hi⟩

variable [Fact p.Prime]

def digit (z : Zp p) (n : ℕ) := (red p n z).val

theorem digit_spec (z : Zp p) (n : ℕ) :
    (digit z n : ZMod (p^n)) = red p n z := ZMod.natCast_zmod_val _

theorem digit_mod (z : Zp p) {i j : ℕ} (h : i ≤ j) :
    digit z j ≡ digit z i [MOD p^i] := by
  rw [← ZMod.natCast_eq_natCast_iff,digit_spec]
  let r := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^i))
  exact ((map_natCast r _).symm.trans (congrArg r (digit_spec z j))).trans (z.property i j h)

theorem digit_add (z w : Zp p) (i : ℕ) :
    digit (z+w) i ≡ digit z i + digit w i [MOD p^i] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,digit_spec,digit_spec,digit_spec,map_add]

theorem of_residues (r : ℕ → ℕ)
    (h : ∀ i j, i ≤ j → r j ≡ r i [MOD p^i]) :
    ∃ z : Zp p, ∀ n : ℕ, digit z n ≡ r n [MOD p^n] := by
  have hc : (fun i => (r i : ZMod (p^i))) ∈ residues p := by
    intro i j hij
    change ZMod.castHom (pow_dvd_pow p hij) (ZMod (p^i)) (r j) = (r i : ZMod (p^i))
    rw [map_natCast,ZMod.natCast_eq_natCast_iff]
    exact h i j hij
  let z : Zp p := ⟨_,hc⟩
  exact ⟨z,fun n => (ZMod.natCast_eq_natCast_iff _ _ _).mp (digit_spec z n)⟩

end Parafree.Adic

end

/-!
## P-adic exponentiation in the inverse limit
-/

noncomputable section

namespace Parafree.Adic.Limit

open Pro.Homology.ProP (term_finite)
open scoped Classical

variable {α : Type} {p : ℕ} [hp : Fact p.Prime]

theorem power_order (x : Free α p) (i : Stage α) :
    ∃ n : ℕ, orderOf (atStage p i x) = p^n :=
  (IsPGroup.iff_orderOf.mp (term_finite (α := ↥i.1) hp.out i.2).2) _

def degree (x : Free α p) (i : Stage α) : ℕ := (power_order x i).choose

theorem degree_spec (x : Free α p) (i : Stage α) :
    orderOf (atStage p i x) = p ^ degree x i := (power_order x i).choose_spec

theorem extend_exp (x : Free α p) (z : Zp p) (i : Stage α) {n : ℕ}
    (hn : degree x i ≤ n) :
    atStage p i x ^ digit z n = atStage p i x ^ digit z (degree x i) := by
  rw [pow_eq_pow_iff_modEq,degree_spec]
  exact digit_mod _ hn

def exponent (x : Free α p) : Multiplicative (Zp p) →* Free α p :=
  MonoidHom.mk' (fun z =>
    ⟨fun i => atStage p i x ^ digit z.toAdd (degree x i),by
      intro i j
      obtain ⟨w,hi,hj⟩ := x.property i j
      refine ⟨w ^ digit z.toAdd (max (degree x i) (degree x j)),?_,?_⟩
      · rw [map_pow,hi]
        exact extend_exp x z.toAdd i (le_max_left _ _)
      · rw [map_pow,hj]
        exact extend_exp x z.toAdd j (le_max_right _ _)⟩) (by
      intro z w
      apply Subtype.ext
      funext i
      change atStage p i x ^ digit (z.toAdd+w.toAdd) (degree x i) =
        atStage p i x ^ digit z.toAdd (degree x i) * atStage p i x ^ digit w.toAdd (degree x i)
      rw [← pow_add,pow_eq_pow_iff_modEq,degree_spec]
      exact digit_add _ _ _)

theorem at_exponent (x : Free α p) (z : Multiplicative (Zp p)) (i : Stage α) :
    atStage p i (exponent x z) = atStage p i x ^ digit z.toAdd (degree x i) := rfl

theorem exponent_commutes (x : Free α p) (z : Multiplicative (Zp p)) :
    Commute (exponent x z) x := by
  apply Subtype.ext
  funext i
  exact ((Commute.refl (atStage p i x)).pow_left (digit z.toAdd (degree x i))).eq

end Parafree.Adic.Limit

end

/-!
## Nontrivial elements have unbounded orders in the finite p-group quotients
-/

noncomputable section

namespace Parafree.Adic.Limit

open Pro.Homology.ProP (term_finite)
open scoped Classical

variable {α : Type} {p : ℕ} [hp : Fact p.Prime]

theorem unbounded {x : Free α p} (hx : x ≠ 1) (n : ℕ) :
    ∃ i : Stage α, n ≤ degree x i := by
  by_contra! h
  have hh : x ^ p^n = 1 := by
    apply Subtype.ext
    funext i
    change atStage p i (x ^ p^n) = 1
    rw [map_pow,← orderOf_dvd_iff_pow_eq_one,degree_spec]
    exact pow_dvd_pow _ (h i).le
  have hr := rigid (e := MonoidHom.id (Free α p)) Function.injective_id hp.out
  exact hr.not_finite hx (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pow_pos hp.out.pos _,hh⟩)

theorem exponent_injective {x : Free α p} (hx : x ≠ 1) :
    Function.Injective (exponent x) := by
  intro z w he
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext n
  obtain ⟨i,hi⟩ := unbounded hx n
  have hh := DFunLike.congr_arg (atStage p i) he
  rw [at_exponent,at_exponent,pow_eq_pow_iff_modEq,degree_spec] at hh
  have ht := ((digit_mod z.toAdd hi).symm.trans (hh.of_dvd (pow_dvd_pow _ hi))).trans
    (digit_mod w.toAdd hi)
  rw [← ZMod.natCast_eq_natCast_iff,digit_spec,digit_spec] at ht
  exact ht

theorem mod_compat {x y : Free α p} {i j : Stage α} (h : i ≤ j) {a b : ℕ}
    (hi : atStage p i x ^ a = atStage p i y)
    (hj : atStage p j x ^ b = atStage p j y) : b ≡ a [MOD p ^ degree x i] := by
  have he : atStage p i (x ^ b) = atStage p i y :=
    Pro.eq_on_fibers (at_anti p h) ((map_pow _ _ _).trans hj)
  rw [map_pow,← hi,pow_eq_pow_iff_modEq,degree_spec] at he
  exact he

theorem in_exponent {x y : Free α p} (hx : x ≠ 1)
    (h : ∀ i, ∃ n : ℕ, atStage p i x ^ n = atStage p i y) :
    y ∈ (exponent x).range := by
  choose r hr using h
  have hu (i j : Stage α) (n : ℕ) (hi : n ≤ degree x i) (hj : n ≤ degree x j) :
      r i ≡ r j [MOD p^n] := by
    have ha := mod_compat (show i ≤ i ⊔ j from le_sup_left) (hr i) (hr _)
    have hb := mod_compat (show j ≤ i ⊔ j from le_sup_right) (hr j) (hr _)
    exact (ha.of_dvd (pow_dvd_pow _ hi)).symm.trans (hb.of_dvd (pow_dvd_pow _ hj))
  choose f hf using unbounded hx
  obtain ⟨z,hz⟩ := of_residues (p := p) (fun n => r (f n)) (fun i j h =>
    hu _ _ _ (h.trans (hf j)) (hf i))
  refine ⟨Multiplicative.ofAdd z,Subtype.ext (funext fun i => ?_)⟩
  change atStage p i (exponent x (Multiplicative.ofAdd z)) = atStage p i y
  rw [at_exponent,← hr i,pow_eq_pow_iff_modEq,degree_spec]
  exact (hz _).trans (hu _ _ _ (hf _) le_rfl)

end Parafree.Adic.Limit

end

/-!
## Maximal abelian subgroups of a free pro-p group are isomorphic to Zp
-/

noncomputable section

namespace Parafree.Adic.Limit

open Pro.Homology.ProP (term_finite)
open scoped Classical

variable {α : Type} {p : ℕ} [hp : Fact p.Prime]

theorem power_basis {C : Subgroup (Free α p)} (hc : MaximalAbelian C) (hn : C ≠ ⊥) :
    ∃ x : Free α p, x ≠ 1 ∧ (exponent x).range = C := by
  let _ : Nontrivial C := (Subgroup.nontrivial_iff_ne_bot C).mpr hn
  obtain ⟨x,hx,h⟩ := primitive C.subtype_injective hp.out
    (fun a b => Subtype.ext (hc.1 _ a.property _ b.property))
  have hr := rigid (e := MonoidHom.id (Free α p)) Function.injective_id hp.out
  have hx' : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  refine ⟨x.val,hx',le_antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    apply (hr.eq_cent hc hx' x.property).ge
    exact mem_cent.mpr (exponent_commutes _ _)
  · intro y hy
    refine in_exponent hx' (fun i => ?_)
    obtain ⟨hf,ht⟩ := term_finite (α := ↥i.1) hp.out i.2
    exact h _ ht (small_test ht (valid i) C.subtype) ⟨y,hy⟩

theorem maximal_iso {C : Subgroup (Free α p)} (hc : MaximalAbelian C) (hn : C ≠ ⊥) :
    Nonempty (C ≃* Multiplicative (Zp p)) := by
  obtain ⟨x,hx,he⟩ := power_basis hc hn
  subst C
  exact ⟨(MulEquiv.ofBijective (exponent x).rangeRestrict
    ⟨fun _ _ h => exponent_injective hx (congrArg Subtype.val h),
     (exponent x).rangeRestrict_surjective⟩).symm⟩

theorem centralizer_iso {x : Free α p} (hx : x ≠ 1) :
    Nonempty (cent x ≃* Multiplicative (Zp p)) := by
  have hr := rigid (e := MonoidHom.id (Free α p)) Function.injective_id hp.out
  exact maximal_iso (hr.maximal hx) (fun h => hx (Subgroup.mem_bot.mp (h ▸ mem_self x)))

end Parafree.Adic.Limit

end

/-!
## The quotients Zp modulo multiplication by a positive integer
-/

noncomputable section

namespace Parafree.Adic

variable {p : ℕ} [hp : Fact p.Prime]

theorem eq_mul_of_digits {x y : Zp p} {d : ℕ}
    (h : ∀ i, d * digit x i ≡ digit y i [MOD p^i]) : d • x = y := by
  apply Subtype.ext
  funext i
  change red p i (d • x) = red p i y
  have he := h i
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,digit_spec,digit_spec] at he
  rw [map_nsmul,nsmul_eq_mul,he]

theorem coprime_surjective (n : ℕ) (h : p.Coprime n) :
    Function.Surjective fun z : Zp p => n • z := by
  intro z
  let r (i : ℕ) := ((n : ZMod (p^i))⁻¹ * red p i z).val
  have hr (i : ℕ) : n * r i ≡ digit z i [MOD p^i] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,digit_spec]
    unfold r
    rw [ZMod.natCast_zmod_val,← mul_assoc,ZMod.coe_mul_inv_eq_one n (h.symm.pow_right i),one_mul]
  have hc (i j : ℕ) (hij : i ≤ j) : r j ≡ r i [MOD p^i] :=
    Nat.ModEq.cancel_left_of_coprime (h.pow_left i)
      ((((hr j).of_dvd (pow_dvd_pow _ hij)).trans (digit_mod z hij)).trans (hr i).symm)
  obtain ⟨x,hx⟩ := of_residues r hc
  exact ⟨x,eq_mul_of_digits fun i => ((hx i).mul_left _).trans (hr i)⟩

theorem reduced_zero (k : ℕ) (z : Zp p) :
    red p k z = 0 ↔ ∃ x : Zp p, p^k • x = z := by
  constructor
  · intro hz
    let r (i : ℕ) := digit z (k+i) / p^k
    have hr (i : ℕ) : p^k * r i = digit z (k+i) := by
      apply Nat.mul_div_cancel'
      rw [← ZMod.natCast_eq_zero_iff]
      have h := digit_mod z (Nat.le_add_right k i)
      rw [← ZMod.natCast_eq_natCast_iff,digit_spec,hz] at h
      exact h
    have hc (i j : ℕ) (h : i ≤ j) : r j ≡ r i [MOD p^i] := by
      apply Nat.ModEq.mul_left_cancel' (pow_ne_zero k hp.out.ne_zero)
      rw [hr,hr,← pow_add]
      exact digit_mod z (Nat.add_le_add_left h _)
    obtain ⟨x,hx⟩ := of_residues r hc
    refine ⟨x,eq_mul_of_digits fun i => ((hx i).mul_left _).trans ?_⟩
    rw [hr]
    exact digit_mod z (Nat.le_add_left _ _)
  · rintro ⟨x,rfl⟩
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem kernel_mul {d : ℕ} (hd : d ≠ 0) :
    ∃ k : ℕ, ∀ z : Zp p, red p k z = 0 ↔ ∃ x : Zp p, d • x = z := by
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.out.ne_one
  refine ⟨k,fun z => ?_⟩
  rw [reduced_zero]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := coprime_surjective n (hp.out.coprime_iff_not_dvd.mpr hn) x
    exact ⟨y,mul_smul _ _ _⟩
  · rintro ⟨x,rfl⟩
    exact ⟨n • x,(mul_smul _ _ _).symm⟩

end Parafree.Adic

end

/-!
## Torsion freeness and noncyclicity for each centralizer
-/

noncomputable section

namespace Parafree.Adic

variable {p : ℕ} [hp : Fact p.Prime]

theorem integer_injective : Function.Injective (diagonal p) := by
  intro i j h
  apply sub_eq_zero.mp
  apply int_zero_of_prime_power_cast hp.out
  intro k
  rw [Int.cast_sub,sub_eq_zero]
  exact congrArg (red p k) h

theorem noncyclic : ¬ IsCyclic (Multiplicative (Zp p)) := by
  intro h
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := Multiplicative (Zp p))
  have hs (z : Zp p) : ∃ k : ℤ, k • x.toAdd = z := by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hx (Multiplicative.ofAdd z))
    exact ⟨k,(toAdd_zpow _ _).symm.trans (congrArg Multiplicative.toAdd hk)⟩
  let d := p + 1
  obtain ⟨y,hy⟩ := coprime_surjective d (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
    x.toAdd
  obtain ⟨k,hk⟩ := hs y
  have he : ((d : ℤ) * k) • x.toAdd = x.toAdd := by
    rw [mul_smul,hk,Nat.cast_smul_eq_nsmul]
    exact hy
  obtain ⟨t,ht⟩ := hs (diagonal p 1)
  have he' : (d : ℤ) * k = 1 := by
    apply integer_injective (p := p)
    calc
      _ = ((d : ℤ) * k) • diagonal p 1 := by rw [← map_zsmul,smul_eq_mul,mul_one]
      _ = _ := by rw [← ht,smul_comm,he]
  have hd : d ∣ 1 := Int.natCast_dvd_natCast.mp ⟨k,by rw [Int.natCast_one,he']⟩
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (Nat.lt_succ_of_le hp.out.one_le) hd

theorem mul_injective (d : ℕ) (hd : d ≠ 0) : Function.Injective fun z : Zp p => d • z := by
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.out.ne_one
  intro x y he
  apply Subtype.ext
  funext i
  have he' : p^k * (n * digit x (k+i)) ≡ p^k * (n * digit y (k+i)) [MOD p^k * p^i] := by
    rw [← pow_add,← ZMod.natCast_eq_natCast_iff,← mul_assoc,← mul_assoc,
      Nat.cast_mul _ (digit x _),Nat.cast_mul _ (digit y _),digit_spec,digit_spec,
      ← nsmul_eq_mul,← nsmul_eq_mul,← map_nsmul,← map_nsmul]
    exact congrArg _ he
  have hu := (hp.out.coprime_iff_not_dvd.mpr hn).pow_left i
  have ht := Nat.ModEq.cancel_left_of_coprime hu
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero k hp.out.ne_zero) he')
  have hs := ((digit_mod x (Nat.le_add_left i k)).symm.trans ht).trans
    (digit_mod y (Nat.le_add_left i k))
  rw [← ZMod.natCast_eq_natCast_iff,digit_spec,digit_spec] at hs
  exact hs

theorem Limit.maximal_noncyclic {α : Type} {C : Subgroup (Limit.Free α p)}
    (hc : MaximalAbelian C) (hn : C ≠ ⊥) : ¬ IsCyclic C := by
  obtain ⟨e⟩ := Limit.maximal_iso hc hn
  exact fun h => noncyclic (e.isCyclic.mp h)

end Parafree.Adic

end
