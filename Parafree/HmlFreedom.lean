module

public import Parafree.HmlRecursion
import Lean.Elab.Tactic.Omega

/-!
# Independence, reduction modulo primes, and the size of the quotient
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Cardinal Finsupp

variable {A I : Type} [AddCommGroup A] [LinearOrder I]
  {w : I → A} {J : Set I} {d : I → Nat.Primes × A}

theorem Meets.independent (hw : Meets w J d) : LinearIndependent ℤ w := by
  apply linearIndependent_iff.mpr
  intro l
  induction l using Finsupp.induction_on_max with
  | zero => exact fun _ => rfl
  | single_add i n l hl hn _ =>
    intro he
    rw [map_add,linearCombination_single] at he
    apply ((hw i).1.1 n hn _).elim
    rw [eq_neg_of_add_eq_zero_left he,linearCombination_apply]
    apply Submodule.neg_mem
    exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _
      (mem_earlier (hl j hj) (Set.mem_univ _)))

abbrev basisFamily (w : I → A) (J : Set I) := w ∘ (Subtype.val : J → I)

abbrev inclusion (w : I → A) (J : Set I) :=
  linearCombination ℤ (basisFamily w J)

theorem Meets.injective (hw : Meets w J d) : Function.Injective (inclusion w J) :=
  hw.independent.comp Subtype.val Subtype.val_injective

omit [LinearOrder I] in
theorem range_inclusion (w : I → A) (J : Set I) :
    (inclusion w J).range = Submodule.span ℤ (w '' J) := by
  rw [inclusion,range_linearCombination,basisFamily,Set.range_comp,Subtype.range_coe]

theorem Meets.reserved (hw : Meets w J d) (r : I → I) (hr : Function.Injective r)
    (hJ : ∀ i, r i ∉ J) :
    Function.Injective (fun i => (inclusion w J).range.mkQ (w (r i))) := by
  intro i j h
  have he := (Submodule.Quotient.eq (inclusion w J).range).mp h
  rw [range_inclusion] at he
  by_contra hn
  apply hw.independent.notMem_span_image (s := insert (r j) J)
    (show r i ∉ insert (r j) J by simp [hr.ne hn,hJ])
  have ht := Submodule.span_mono (R := ℤ) (Set.image_mono (f := w)
    (Set.subset_insert (r j) J)) he
  have hj : w (r j) ∈ Submodule.span ℤ (w '' insert (r j) J) :=
    Submodule.subset_span ⟨_,Set.mem_insert _ _,rfl⟩
  simpa only [sub_add_cancel] using Submodule.add_mem _ ht hj

theorem of_mult_dvd {p : ℕ} {n : ℤ} (h : (p : ℤ) ∣ n) (x : A) :
    n • x ∈ multiples A p := by
  obtain ⟨m,rfl⟩ := h
  rw [mul_smul,natCast_zsmul]
  exact mult_mem _ _

theorem Meets.pure_prime (hw : Meets w J d) {p : ℕ} (hp : p.Prime)
    (l : J →₀ ℤ) (he : inclusion w J l ∈ multiples A p) :
    l ∈ multiples (J →₀ ℤ) p := by
  induction l using Finsupp.induction_on_max with
  | zero => exact Submodule.zero_mem _
  | single_add i n l hl _ ih =>
    rw [map_add] at he
    have hu : inclusion w J l ∈ earlier w i.val J := by
      rw [inclusion,linearCombination_apply]
      exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _
        (mem_earlier (show j.val < i.val from hl j hj) j.property))
    have hd : (p : ℤ) ∣ n := by
      by_contra hn
      have hc : IsCoprime (p : ℤ) n := by
        rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
        exact fun h => hn (Int.natCast_dvd.mpr h)
      apply (hw i).1.2 _ hp
      apply cancel_coprime le_sup_right hc
      have hl' : inclusion w J l ∈ earlier w i.val J ⊔ multiples A p :=
        (le_sup_left (b := multiples A p)) hu
      have ht := (Submodule.add_mem_iff_left _ hl').mp ((le_sup_right (a := earlier w i.val J)) he)
      rw [inclusion,linearCombination_single] at ht
      exact ht
    have hi : single i n ∈ multiples (J →₀ ℤ) p := by
      obtain ⟨m,rfl⟩ := hd
      exact mem_mult.mpr ⟨single i m,by
        rw [← natCast_zsmul,Finsupp.smul_single,smul_eq_mul]⟩
    have hg : inclusion w J (single i n) ∈ multiples A p := by
      rw [inclusion,linearCombination_single]
      exact of_mult_dvd hd _
    exact Submodule.add_mem _ hi (ih ((Submodule.add_mem_iff_right _ hg).mp he))

theorem Meets.full_prime (hw : Meets w J d)
    (hd : ∀ p : Nat.Primes, ∀ a : A, ∃ i ∈ J, d i = (p,a)) {p : ℕ} (hp : p.Prime)
    (a : A) : a ∈ (inclusion w J).range ⊔ multiples A p := by
  obtain ⟨i,hi,he⟩ := hd ⟨p,hp⟩ a
  have hx := (hw i).2
  rw [he] at hx
  rw [range_inclusion]
  have hl : earlier w i J ⊔ Submodule.span ℤ {w i} ≤ Submodule.span ℤ (w '' J) :=
    sup_le (earlier_le (fun j _ hj => Submodule.subset_span ⟨j,hj,rfl⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i,hi,rfl⟩))
  exact (sup_le_sup_right hl (multiples A p)) hx

end Parafree.Pro.Homology.Simultaneous
