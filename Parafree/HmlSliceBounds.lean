module

public import Parafree.WeightOperator
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The two degrees in (3) and their monomial coefficients
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


abbrev Laurent (x : M.D) := Poly M.act L.W.kernel (T.H m) x

theorem coeff_sub (s : Bool) (n : ℤ) (hx : x ∈ L.DH) (hy : y ∈ L.DH) :
    L.coeff s (x-y) n = L.coeff s x n - L.coeff s y n := by
  apply eq_sub_of_add_eq
  rw [← L.coeff_add s n (sub_mem hx hy) hy, sub_add_cancel]

theorem coeff_eq (s : Bool) (hx : x ∈ L.DH) (hy : y ∈ L.DH)
    (h : ∀ n, L.coeff s x n = L.coeff s y n) : x = y := by
  apply sub_eq_zero.mp
  apply L.coeff_ext s (sub_mem hx hy)
  intro n
  rw [coeff_sub _ s _ hx hy,h,sub_self]

theorem coeff_monomial (s : Bool) {u : M.D} (hu : u ∈ L.DK) (j n : ℤ) :
    L.coeff s (u * M.act (L.t^j)) n = if j = n then u else 0 := by
  have ht : L.t^j ∈ T.H m := (L.power j).property
  have he : (L.w s).val (L.t^j) = orient s j := L.power_degree s j
  rw [Window.coeff,L.block_scalar s _ (in_hull ht) hu]
  have hb := L.block_term s ht (one_mem (hull M.act (T.N m))) (orient s n)
  simp only [one_mul,he,(orient_inj s).eq_iff] at hb
  rw [hb]
  split
  · subst j
    rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  rw [mul_zero,zero_mul]

theorem agree (h : Laurent L x) (s r : Bool) (n : ℤ) : L.coeff s x n = L.coeff r x n := by
  induction h with
  | zero => rw [L.coeff_zero,L.coeff_zero]
  | @single t u ht hu =>
    have he (r : Bool) : (L.w r).val t = orient r n ↔ L.W.val t = n := (orient_inj r).eq_iff
    have hb (r : Bool) :
        L.block r (M.act t) (orient r n) = if L.W.val t = n then M.act t else 0 := by
      have hh := L.block_term r ht (one_mem (hull M.act (T.N m))) (orient r n)
      simpa only [one_mul,he] using hh
    rw [Window.coeff,Window.coeff,L.block_scalar s _ (in_hull ht) hu,
      L.block_scalar r _ (in_hull ht) hu,hb,hb]
  | add h k ih ik =>
    have hh := h.mem_hull L.W.kernel_le
    have hk := k.mem_hull L.W.kernel_le
    rw [L.coeff_add _ _ hh hk,L.coeff_add r _ hh hk,ih,ik]

end Parafree.Fractions.Slice

end

/-!
## Laurent truncations characterized by bounds on both extreme degrees
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


/-- For the positive direction this means deg⁺ y < a ≤ deg⁻ (x-y).
For the negative direction the bound 1-a gives deg⁺ (x-y) < a ≤ deg⁻ y. -/
def Truncates (s : Bool) (a : ℤ) (x y : M.D) : Prop :=
  Laurent L y ∧
  (∀ n, a ≤ orient s n → L.coeff (!s) y n = 0) ∧
  (∀ n, orient s n < a → L.coeff s (x-y) n = 0)

theorem truncated (hx : x ∈ L.DH) (h : Truncates L s a x y) (n : ℤ) :
    L.coeff s y n = if orient s n < a then L.coeff s x n else 0 := by
  split
  · rename_i hn
    have hh := h.2.2 n hn
    rw [coeff_sub _ _ _ hx (h.1.mem_hull L.W.kernel_le),sub_eq_zero] at hh
    exact hh.symm
  · rename_i hn
    exact (agree L h.1 s (!s) n).trans (h.2.1 n (le_of_not_gt hn))

theorem unique {z : M.D} (hx : x ∈ L.DH) (h : Truncates L s a x y)
    (k : Truncates L s a x z) : y = z :=
  coeff_eq L s (h.1.mem_hull L.W.kernel_le) (k.1.mem_hull L.W.kernel_le)
    (fun n => (truncated L hx h n).trans (truncated L hx k n).symm)

theorem exists_truncation (hx : x ∈ L.DH) (s : Bool) (a : ℤ) :
    ∃ (S : Finset ℤ), Truncates L s a x
      (∑ j ∈ S, L.coeff s x j * M.act (L.t^j)) := by
  obtain ⟨d,hd⟩ := L.coeff_lower s x
  let S := (Finset.range (a-d).toNat).image (fun j : ℕ => orient s (d+j))
  have hs (n : ℤ) : n ∈ S ↔ d ≤ orient s n ∧ orient s n < a := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      rw [orient_invol]
      rw [Finset.mem_range] at hj
      omega
    intro h
    exact Finset.mem_image.mpr ⟨(orient s n-d).toNat,Finset.mem_range.mpr (by omega),by
      rw [show d + ((orient s n-d).toNat : ℤ) = orient s n by omega,orient_invol]⟩
  let f (j : ℤ) := L.coeff s x j * M.act (L.t^j)
  have hf (j : ℤ) : Laurent L (f j) := Poly.single (L.power j).property (L.coeff_mem s j hx)
  have hl (I : Finset ℤ) : Laurent L (∑ j ∈ I, f j) := by
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact .zero
    | insert i J hi ih => rw [Finset.sum_insert hi];exact (hf i).add ih
  have he (r : Bool) (n : ℤ) : L.coeff r (∑ j ∈ S, f j) n =
      if n ∈ S then L.coeff s x n else 0 := by
    rw [L.coeff_sum r S f (fun j _ => (hf j).mem_hull L.W.kernel_le)]
    simp only [f,coeff_monomial L r (L.coeff_mem s _ hx)]
    exact Finset.sum_ite_eq' S _ _
  refine ⟨S,hl S,?_,?_⟩
  · intro n hn
    rw [he,if_neg (fun h => (hs n |>.mp h).2.not_ge hn)]
  intro n hn
  rw [coeff_sub L s _ hx ((hl S).mem_hull L.W.kernel_le),he]
  split
  · exact sub_self _
  rename_i h
  rw [hd n (lt_of_not_ge (fun h' => h ((hs n).mpr ⟨h',hn⟩))),sub_zero]

end Parafree.Fractions.Slice

end
