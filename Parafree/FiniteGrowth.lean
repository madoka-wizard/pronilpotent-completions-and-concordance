module

public import Parafree.TowerQuotients
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Lean.Elab.Tactic.Omega

/-!
# Finite sets with small expansion in a virtually abelian group
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G]


/-- A factor of two suffices to find a dependence of two families. -/
def SmallGrowth (G : Type u) [Group G] : Prop :=
  ∀ S : Finset G, ∃ F E : Finset G, E.card < 2 * F.card ∧
    ∀ x ∈ F, ∀ y ∈ S, x*y ∈ E

private theorem poly_bound (r c : ℕ) : ∃ n : ℕ, (n+1)^r * c < 2^n := by
  have double (m : ℕ) : 2*m+1 ≤ 2^(m+1) := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ (2 : ℕ) (m+1)]; omega
  let s := r+c+3
  let n := 2^(2*(s+1))
  have hs : (2*(s+1)+1)*r + c < n := by
    have hu := Nat.mul_le_mul (double s) (double s)
    have he : n = 2^(s+1) * 2^(s+1) := by rw [← pow_add,← two_mul]
    rw [he]
    apply lt_of_lt_of_le _ hu
    have h₁ : 2*r+c < (2*s+1)*2 := by dsimp [s]; omega
    have h₂ : r+2 ≤ 2*s+1 := by dsimp [s]; omega
    rw [show 2*(s+1)+1 = 2*s+1 + 2 from by omega,add_mul,add_assoc]
    exact lt_of_lt_of_le (Nat.add_lt_add_left h₁ _) (by
      rw [← Nat.mul_add];exact Nat.mul_le_mul_left _ h₂)
  refine ⟨n,lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) hs)⟩
  rw [pow_add,pow_mul]
  have hn : n+1 ≤ 2^(2*(s+1)+1) := by
    rw [pow_succ]
    have hn' : 0 < n := Nat.pow_pos (by decide)
    change n+1 ≤ n*2
    omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hn r) (Nat.lt_two_pow_self.le)

omit [Group G] in
private theorem small_step (F : ℕ → Finset G) (r c : ℕ)
    (hne : (F 0).Nonempty) (hub : ∀ n, (F n).card ≤ (n+1)^r*c) :
    ∃ n, (F (n+1)).card < 2 * (F n).card := by
  by_contra! h
  have aux (n) : 2^n ≤ (F n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr hne
    | succ n ih =>
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul_left _ ih) (h n)
  obtain ⟨n,hn⟩ := poly_bound r c
  exact (not_le_of_gt hn) ((aux n).trans (hub n))

private theorem boxes {A : Type v} [CommGroup A] {I : Type w} [Fintype I] (a : I → A) :
    ∃ b : ∀ n : ℕ, (I → Fin (n+1)) → A,
      ∀ n z i, ∃ z', b n z * a i = b (n+1) z' := by
  classical
  refine ⟨fun _ z => ∏ i, a i ^ (z i).val,?_⟩
  intro n z i
  let z' (j : I) : Fin (n+2) :=
    ⟨(z j).val + if j = i then 1 else 0,by split <;> omega⟩
  refine ⟨z',?_⟩
  change (∏ j, a j ^ (z j).val) * a i =
    ∏ j, a j ^ ((z j).val + if j = i then 1 else 0)
  rw [Finset.prod_congr rfl (fun j _ => pow_add (a j) (z j).val (if j = i then 1 else 0)),
    Finset.prod_mul_distrib]
  congr 1
  symm
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

theorem VirtAb.smallGrowth (h : VirtAb G) : SmallGrowth G := by
  classical
  obtain ⟨A,hfin,hcomm⟩ := h
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (hcomm _ x.property _ y.property) }
  let T := G ⧸ A
  let _ : Fintype T := Fintype.ofFinite _
  let s (t : T) : G := (Quotient.out t)⁻¹
  have decomp (x : G) : ∃ y : A, ∃ t : T, x = y.val * s t := by
    let t : T := ↑(x⁻¹)
    have hq : (↑(x⁻¹) : G ⧸ A) = ↑(Quotient.out t) := (Quotient.out_eq t).symm
    have hm : x * Quotient.out t ∈ A := by simpa using QuotientGroup.eq.mp hq
    exact ⟨⟨_,hm⟩,t,by simp [s]⟩
  intro S
  let I := T × ↥S
  choose a target he using fun i : I => decomp (s i.1 * i.2.val)
  obtain ⟨b,hb⟩ := boxes a
  let F (n : ℕ) := Finset.univ.image (fun z : (I → Fin (n+1)) × T =>
    (b n z.1).val * s z.2)
  have hne : (F 0).Nonempty := Finset.univ_nonempty.image _
  have bound (n) : (F n).card ≤ (n+1)^Fintype.card I * Fintype.card T := by
    refine le_trans (Finset.card_image_le) ?_
    simp
  obtain ⟨n,hn⟩ := small_step F _ _ hne bound
  refine ⟨F n,F (n+1),hn,?_⟩
  intro x hx y hy
  obtain ⟨⟨z,t⟩,_,rfl⟩ := Finset.mem_image.mp hx
  let i : I := (t,⟨y,hy⟩)
  obtain ⟨z',hz⟩ := hb n z i
  refine Finset.mem_image.mpr ⟨(z',target i),Finset.mem_univ _,?_⟩
  change (b (n+1) z').val * s (target i) = (b n z).val * s i.1 * i.2.val
  rw [mul_assoc,he i,← mul_assoc,← hz]
  rfl

end Parafree.Fractions
