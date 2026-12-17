module

public import Parafree.HmlCyclicRefinement
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A directed chain condition and the degree filtration of a skew Laurent ring
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G D : Type u} [Group G] [DivisionRing D]
  {σ : G →* D} {H J N : Subgroup G} {x y a b : D} {m n : ℕ}

/-- A left ideal described in ambient coordinates. -/
structure LeftPart (S : Subring D) (I : Set D) : Prop where
  inside : I ⊆ S
  zero : 0 ∈ I
  sub : ∀ {a b}, a ∈ I → b ∈ I → a - b ∈ I
  left : ∀ {a b}, a ∈ S → b ∈ I → a * b ∈ I

def LeftChain (S : Subring D) : Prop :=
  ∀ {ι : Type u} [Nonempty ι] (I : ι → Set D), (∀ i, LeftPart S (I i)) →
    Directed (· ⊆ ·) I → ∃ i, ∀ j, I j ⊆ I i

theorem LeftChain.division (S : Subring D) (hu : ∀ x ∈ S, x⁻¹ ∈ S) : LeftChain S := by
  classical
  intro ι h I hI _
  by_cases hn : ∃ i, ∃ x ∈ I i, x ≠ 0
  · obtain ⟨i,x,hx,hne⟩ := hn
    refine ⟨i,fun j y hy => ?_⟩
    have hh := (hI i).left (S.mul_mem ((hI j).inside hy) (hu _ ((hI i).inside hx))) hx
    rwa [mul_assoc,inv_mul_cancel₀ hne,mul_one] at hh
  obtain ⟨i⟩ := h
  refine ⟨i,fun j y hy => ?_⟩
  have he : y = 0 := Classical.byContradiction fun h => hn ⟨_,_,hy,h⟩
  rw [he];exact (hI i).zero

theorem Poly.conjugated [N.Normal] [H.Normal] (g : G) (hx : Poly σ N H x) :
    Poly σ N H (conj σ g x) := by
  induction hx with
  | zero => rw [map_zero];exact .zero
  | single hg ha =>
    rw [map_mul,conj_act]
    exact .single (Subgroup.Normal.conj_mem inferInstance _ hg _) (conj_mem _ ha)
  | add _ _ u v => rw [map_add];exact .add u v

namespace CyclicStep

variable (A : CyclicStep H J) (σ : G →* D) (N : Subgroup G)

/-- All degrees strictly below n, with negative degrees excluded. -/
def short : ℕ → D → Prop
  | 0, x => x = 0
  | n+1, x => ∃ a, Poly σ N H a ∧ short n (x - σ (A.lift^n) * a)

theorem short_zero (n : ℕ) : A.short σ N n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ⟨0,.zero,by rw [mul_zero,sub_zero];exact ih⟩

variable {A σ N}

theorem short_succ (hx : A.short σ N n x) : A.short σ N (n+1) x :=
  ⟨0,.zero,by rw [mul_zero,sub_zero];exact hx⟩

theorem short_mono (h : m ≤ n) (hx : A.short σ N m x) : A.short σ N n x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact short_succ ih

theorem short_sub (hx : A.short σ N n x) (hy : A.short σ N n y) :
    A.short σ N n (x-y) := by
  induction n generalizing x y with
  | zero => rw [short] at hx hy ⊢;rw [hx,hy,sub_self]
  | succ n ih =>
    obtain ⟨a,ha,hu⟩ := hx
    obtain ⟨b,hb,hv⟩ := hy
    refine ⟨a-b,by rw [sub_eq_add_neg];exact ha.add hb.neg,?_⟩
    rw [mul_sub,sub_sub_sub_comm]
    exact ih hu hv

theorem short_add (hx : A.short σ N n x) (hy : A.short σ N n y) :
    A.short σ N n (x+y) := by
  have h := short_sub hx (short_sub (A.short_zero σ N n) hy)
  rwa [zero_sub,sub_neg_eq_add] at h

theorem short_left [N.Normal] (hb : Poly σ N H b) (hx : A.short σ N n x) :
    A.short σ N n (b*x) := by
  letI := A.lower
  induction n generalizing x with
  | zero => rw [short] at hx ⊢;rw [hx,mul_zero]
  | succ n ih =>
    obtain ⟨a,ha,hu⟩ := hx
    refine ⟨_,(hb.conjugated (A.lift^n)⁻¹).mul ha,?_⟩
    rw [← mul_assoc,← move_back, mul_assoc,← mul_sub]
    exact ih hu

theorem short_shift (hx : A.short σ N n x) : A.short σ N (n+1) (σ A.lift*x) := by
  induction n generalizing x with
  | zero =>
    rw [short] at hx
    rw [hx,mul_zero];exact A.short_zero _ _ _
  | succ n ih =>
    obtain ⟨a,ha,hu⟩ := hx
    exact ⟨a,ha,by rw [pow_succ',map_mul,mul_assoc,← mul_sub];exact ih hu⟩

theorem short_pad (m : ℕ) (hx : A.short σ N n x) :
    A.short σ N (n+m) (σ (A.lift^m)*x) := by
  induction m with
  | zero => simpa only [pow_zero,map_one,one_mul,Nat.add_zero] using hx
  | succ m ih => rw [pow_succ',map_mul,mul_assoc];exact short_shift ih

end CyclicStep

end Parafree.Fractions

end

/-!
## Clearing negative degrees and taking leading coefficient ideals
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G D : Type u} [Group G] [DivisionRing D]
  {σ : G →* D} {H J N : Subgroup G} {x y a b : D} {m n : ℕ}

namespace CyclicStep

variable (A : CyclicStep H J)

theorem shift_single {g : G} (hg : g ∈ J) (ha : a ∈ hull σ N) [N.Normal] :
    ∃ m n : ℕ, A.short σ N n (σ (A.lift^m)*(a*σ g)) := by
  let m := (-A.deg g).toNat
  let n := (A.deg g).toNat
  let u := (A.lift^n)⁻¹ * A.lift^m
  have hpow (d : ℕ) : A.deg (A.lift^d) = (d : ℤ) := by
    simpa only [zpow_natCast] using A.degree (d : ℤ)
  have uu : u*g ∈ H := by
    have hu := J.inv_mem (J.pow_mem A.mem n)
    have hv := J.pow_mem A.mem m
    rw [← A.ker _ (J.mul_mem (J.mul_mem hu hv) hg),
      A.prod _ (J.mul_mem hu hv) _ hg,A.prod _ hu _ hv,
      A.toLayer.inv (J.pow_mem A.mem n),hpow,hpow]
    dsimp [n,m]
    omega
  have hc : Poly σ N H (σ u*(a*σ g)) := by
    rw [← mul_assoc,move_across σ u a,mul_assoc,← map_mul]
    exact .single uu (conj_mem _ ha)
  refine ⟨m,n+1,_,hc,?_⟩
  rw [← mul_assoc (σ (A.lift^n)) (σ u),← map_mul,show A.lift^n*u = A.lift^m from mul_inv_cancel_left _ _,
    sub_self]
  exact short_zero _ _ _ _

theorem shift [N.Normal] (hx : Poly σ N J x) :
    ∃ m n : ℕ, A.short σ N n (σ (A.lift^m)*x) := by
  induction hx with
  | zero => exact ⟨0,0,by rw [mul_zero];rfl⟩
  | single hg ha => exact A.shift_single hg ha
  | add _ _ u v =>
    obtain ⟨m,n,hu⟩ := u
    obtain ⟨r,s,hv⟩ := v
    have h₁ := short_pad r hu
    have h₂ := short_pad m hv
    rw [← mul_assoc,← map_mul,← pow_add,Nat.add_comm r m] at h₁
    rw [← mul_assoc,← map_mul,← pow_add] at h₂
    refine ⟨m+r,max (n+r) (s+m),?_⟩
    rw [mul_add]
    exact short_add (short_mono (le_max_left _ _) h₁) (short_mono (le_max_right _ _) h₂)

def leading (σ : G →* D) (N : Subgroup G) (I : Set D) (n : ℕ) : Set D :=
  {a | Poly σ N H a ∧ ∃ x ∈ I, A.short σ N n (x - σ (A.lift^n) * a)}

variable [N.Normal] {I L : Set D}

theorem lead_part (hi : LeftPart (polynomials σ N J) I) (n : ℕ) :
    LeftPart (polynomials σ N H) (A.leading σ N I n) := by
  letI := A.lower
  refine ⟨fun _ h => h.1,⟨.zero,0,hi.zero,?_⟩,?_,?_⟩
  · rw [mul_zero,sub_zero];exact short_zero _ _ _ _
  · rintro a b ⟨ha,x,hx,hx'⟩ ⟨hb,y,hy,hy'⟩
    refine ⟨by rw [sub_eq_add_neg];exact ha.add hb.neg,_,hi.sub hx hy,?_⟩
    rw [mul_sub,sub_sub_sub_comm]
    exact short_sub hx' hy'
  rintro a b ha ⟨hb,x,hx,hx'⟩
  change Poly σ N H a at ha
  have hc := ha.conjugated (A.lift^n)
  refine ⟨ha.mul hb,_,hi.left (hc.mono A.le) hx,?_⟩
  rw [← mul_assoc (σ (A.lift^n)) a b,move_across σ _ a,mul_assoc,← mul_sub]
  exact short_left hc hx'

theorem lead_mono (hi : I ⊆ L) (hl : LeftPart (polynomials σ N J) L)
    (hm : m ≤ n) : A.leading σ N I m ⊆ A.leading σ N L n := by
  rintro a ⟨ha,x,hx,hx'⟩
  have hu : a ∈ A.leading σ N L m := ⟨ha,x,hi hx,hx'⟩
  clear hx hx' x
  induction hm with
  | refl => exact hu
  | @step n _ ih =>
    obtain ⟨_,x,hx,he⟩ := ih
    refine ⟨ha,_,hl.left (Poly.act A.mem) hx,?_⟩
    rw [pow_succ',map_mul,mul_assoc,← mul_sub]
    exact short_shift he

end CyclicStep

end Parafree.Fractions

end

/-!
## The ascending chain condition along central cyclic flags
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G D : Type u} [Group G] [DivisionRing D]
  {σ : G →* D} {H J N : Subgroup G} {x y a b : D} {m n : ℕ}

namespace CyclicStep

variable (A : CyclicStep H J) [N.Normal]

theorem lead_detect {I L : Set D} (hI : LeftPart (polynomials σ N J) I)
    (hL : LeftPart (polynomials σ N J) L) (hl : L ⊆ I)
    (hs : ∀ n : ℕ, A.leading σ N I n ⊆ A.leading σ N L n) : I ⊆ L := by
  have aux (n : ℕ) {z : D} (hz : z ∈ I) (hd : A.short σ N n z) : z ∈ L := by
    induction n generalizing z with
    | zero => rw [show z = 0 from hd];exact hL.zero
    | succ n ih =>
      obtain ⟨a,ha,hh⟩ := hd
      obtain ⟨_,w,hw,hw'⟩ := hs n (show a ∈ A.leading σ N I n from ⟨ha,z,hz,hh⟩)
      have h := short_sub hh hw'
      rw [sub_sub_sub_cancel_right] at h
      have ht := ih (hI.sub hz (hl hw)) h
      simpa only [zero_sub,sub_neg_eq_add,sub_add_cancel] using hL.sub ht (hL.sub hL.zero hw)
  intro x hx
  obtain ⟨m,n,hd⟩ := A.shift (show Poly σ N J x from hI.inside hx)
  have hc := J.pow_mem A.mem m
  have ht := aux n (hI.left (Poly.act hc) hx) hd
  have hu := hL.left (Poly.act (J.inv_mem hc)) ht
  rwa [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at hu

include A in
theorem chain (hr : LeftChain (polynomials σ N H)) : LeftChain (polynomials σ N J) := by
  intro ι hι I hi hdir
  let L (w : ι × ℕ) := A.leading σ N (I w.1) w.2
  have hL : Directed (· ⊆ ·) L := by
    rintro ⟨i,m⟩ ⟨j,n⟩
    obtain ⟨k,hk,hk'⟩ := hdir i j
    exact ⟨(k,max m n),A.lead_mono hk (hi _) (le_max_left m n),
      A.lead_mono hk' (hi _) (le_max_right m n)⟩
  obtain ⟨⟨j,d⟩,hj⟩ := hr L (fun w => A.lead_part (hi w.1) w.2) hL
  have small (r : ℕ) : ∃ k, I j ⊆ I k ∧ ∀ n < r, ∀ i,
      A.leading σ N (I i) n ⊆ A.leading σ N (I k) n := by
    induction r with
    | zero => exact ⟨j,Set.Subset.rfl,fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
    | succ r ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      have hd : Directed (· ⊆ ·) (fun i => A.leading σ N (I i) r) := by
        intro a b
        obtain ⟨c,hc,hc'⟩ := hdir a b
        exact ⟨c,A.lead_mono hc (hi _) le_rfl,A.lead_mono hc' (hi _) le_rfl⟩
      obtain ⟨i,hmax⟩ := hr _ (fun i => A.lead_part (hi i) r) hd
      obtain ⟨l,hl,hl'⟩ := hdir i k
      refine ⟨l,hk.trans hl',fun n hn a => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with h|h
      · subst n
        exact (hmax a).trans (A.lead_mono hl (hi _) le_rfl)
      exact (hk' n h a).trans (A.lead_mono hl' (hi _) le_rfl)
  obtain ⟨k,hk,hk'⟩ := small d
  refine ⟨k,fun i => ?_⟩
  obtain ⟨l,hl,hl'⟩ := hdir i k
  refine hl.trans (A.lead_detect (hi l) (hi k) hl' (fun n => ?_))
  rcases lt_or_ge n d with hn | hn
  · exact hk' n hn l
  exact (hj (l,n)).trans (A.lead_mono hk (hi k) hn)

end CyclicStep

theorem CyclicFlag.chain (F : CyclicFlag J N) [hN : N.Normal] (σ : G →* D) :
    LeftChain (polynomials σ N J) := by
  revert hN
  induction F with
  | nil J =>
    intro hN
    apply LeftChain.division
    intro x hx
    exact Poly.scalar (inv_mem ((show Poly σ J J x from hx).mem_hull le_rfl))
  | @step H J N A F ih =>
    intro hN
    exact A.chain ih

end Parafree.Fractions

end

/-!
## Stabilization inside a finite free module by elimination of one coordinate
-/

noncomputable section

namespace Parafree.Fractions

universe u

variable {G D : Type u} [Group G] [DivisionRing D]
  {σ : G →* D} {H J N : Subgroup G} {x y a b : D} {m n : ℕ}

variable {β : Type*} {S : Subring D}

structure FreePart (S : Subring D) (I : Set (β → D)) : Prop where
  inside : ∀ {x}, x ∈ I → ∀ t, x t ∈ S
  zero : 0 ∈ I
  sub : ∀ {x y}, x ∈ I → y ∈ I → x-y ∈ I
  left : ∀ {c x}, c ∈ S → x ∈ I → c • x ∈ I

namespace FreePart

variable {I : Set (β → D)}

def single (I : Set (β → D)) (U : Finset β) (t : β) : Set D :=
  {a | ∃ x ∈ I, (∀ k ∉ U, x k = 0) ∧ x t = a}

theorem coord (h : FreePart S I) (U : Finset β) (t : β) :
    LeftPart S (single I U t) := by
  refine ⟨?_,⟨0,h.zero,fun _ _ => rfl,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,hx,_,rfl⟩
    exact h.inside hx _
  · rintro _ _ ⟨x,hx,he,rfl⟩ ⟨y,hy,hf,rfl⟩
    exact ⟨x-y,h.sub hx hy,fun k hk => by rw [Pi.sub_apply,he _ hk,hf _ hk,sub_zero],rfl⟩
  rintro a _ ha ⟨x,hx,he,rfl⟩
  exact ⟨a • x,h.left ha hx,fun k hk => by rw [Pi.smul_apply,he _ hk,smul_zero],rfl⟩

theorem single_mono {I L : Set (β → D)} (h : I ⊆ L) (U : Finset β) (t : β) :
    single I U t ⊆ single L U t := by
  rintro _ ⟨x,hx,he,rfl⟩
  exact ⟨x,h hx,he,rfl⟩

end FreePart

theorem LeftChain.power (h : LeftChain S) [Finite β] {ι : Type u} [Nonempty ι]
    (I : ι → Set (β → D)) (hi : ∀ i, FreePart S (I i)) (hd : Directed (· ⊆ ·) I) :
    ∃ i, ∀ j, I j ⊆ I i := by
  classical
  let _ := Fintype.ofFinite β
  have P (T : Finset β) :
      ∃ i, ∀ j, ∀ x ∈ I j, (∀ k ∉ T, x k = 0) → x ∈ I i := by
    induction T using Finset.induction_on with
    | empty =>
      let i : ι := Classical.arbitrary _
      refine ⟨i,fun j x _ hx => ?_⟩
      rw [show x = 0 from funext fun k => hx _ (Finset.notMem_empty _)]
      exact (hi i).zero
    | @insert t U _ ih =>
      obtain ⟨i,hh⟩ := ih
      let F (i) := FreePart.single (I i) (insert t U) t
      have hf : Directed (· ⊆ ·) F := by
        intro j k
        obtain ⟨l,h₁,h₂⟩ := hd j k
        exact ⟨l,FreePart.single_mono h₁ _ _,FreePart.single_mono h₂ _ _⟩
      obtain ⟨j,hj⟩ := h F (fun a => (hi a).coord _ _) hf
      obtain ⟨k,hk,hk'⟩ := hd i j
      refine ⟨k,fun a x hx he => ?_⟩
      obtain ⟨y,hy,hy',ht⟩ := hj a (show x t ∈ F a from ⟨x,hx,he,rfl⟩)
      obtain ⟨l,hl,hl'⟩ := hd j a
      have hc : x-y ∈ I i := by
        refine hh l _ ((hi l).sub (hl' hx) (hl hy)) (fun b hb => ?_)
        rw [Pi.sub_apply]
        by_cases hbt : b = t
        · rw [hbt,ht,sub_self]
        have hn : b ∉ insert t U := by simp [hbt,hb]
        rw [he _ hn,hy' _ hn,sub_zero]
      have hv := (hi k).sub (hk hc) ((hi k).sub (hi k).zero (hk' hy))
      simpa only [zero_sub,sub_neg_eq_add,sub_add_cancel] using hv
  obtain ⟨i,hh⟩ := P Finset.univ
  exact ⟨i,fun j x hx => hh j x hx (fun k hk => (hk (Finset.mem_univ _)).elim)⟩

end Parafree.Fractions

end
