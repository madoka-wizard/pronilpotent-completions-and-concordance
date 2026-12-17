module

public import Parafree.HmlCoboundary
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Parafree.HmlHurewicz
public import Parafree.HmlRationalRank
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Subgroups of free abelian groups of unrestricted rank
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finsupp Submodule.IsPrincipal

variable {W I : Type} [AddCommGroup W]

section
variable [LinearOrder I] (v : W →ₗ[ℤ] I →₀ ℤ)

def segment (i : I) : Submodule ℤ W where
  carrier := {x | ∀ j, i < j → v x j = 0}
  zero_mem' := by intro j _; simp
  add_mem' := by
    intro x y hx hy j hj
    rw [map_add,Finsupp.add_apply,hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro a x hx j hj
    rw [map_smul,Finsupp.smul_apply,hx j hj,smul_zero]

def coord (i : I) : W →ₗ[ℤ] ℤ := (lapply i).comp v

theorem leading (i : I) :
    ∃ x ∈ segment v i, ∀ y ∈ segment v i, ∃ a : ℤ, v y i = a • v x i := by
  let L : Ideal ℤ := (segment v i).map (coord v i)
  obtain ⟨x,hx,he⟩ := generator_mem L
  refine ⟨x,hx,fun y hy => ?_⟩
  change ∃ a : ℤ, coord v i y = a • coord v i x
  rw [he]
  exact (mem_iff_eq_smul_generator L).mp ⟨y,hy,rfl⟩

theorem free_inside [WellFoundedLT I] (hi : Function.Injective v) : Module.Free ℤ W := by
  classical
  choose t ht hl using leading v
  let J := {i : I // v (t i) i ≠ 0}
  let b : J → W := fun i => t i.val
  have hb : LinearIndependent ℤ b := by
    apply linearIndependent_iff.mpr
    intro a
    induction a using Finsupp.induction_on_max with
    | zero => intro; rfl
    | single_add i n a ha hn _ =>
      intro he
      rw [map_add,linearCombination_single] at he
      have hz : coord v i.val (linearCombination ℤ b a) = 0 := by
        rw [linearCombination_apply,Finsupp.sum,map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j.val < i.val := ha j hj
        have h0 : coord v i.val (b j) = 0 := ht j.val i.val hji
        rw [map_smul,h0,smul_zero]
      have h := congrArg (coord v i.val) he
      rw [map_add,map_smul,hz,add_zero,map_zero,smul_eq_mul] at h
      exact False.elim ((mul_ne_zero hn i.property) h)
  let L := Submodule.span ℤ (Set.range b)
  have reduce (x : W) (h : x ≠ 0) : ∃ i : I, x ∈ segment v i ∧ v x i ≠ 0 := by
    have hh : v x ≠ 0 := fun e => h (hi (e.trans (map_zero v).symm))
    let S := (v x).support
    have hs : S.Nonempty := support_nonempty_iff.mpr hh
    refine ⟨S.max' hs,fun j hj => ?_,mem_support_iff.mp (S.max'_mem hs)⟩
    exact notMem_support_iff.mp (fun h => hj.not_ge (S.le_max' j h))
  have all (i : I) : ∀ x ∈ segment v i, v x i ≠ 0 → x ∈ L := by
    refine wellFounded_lt.induction (C := fun j : I => ∀ x ∈ segment v j, v x j ≠ 0 → x ∈ L) i ?_
    · intro i ih
      intro x hx hn
      obtain ⟨a,ha⟩ := hl i x hx
      have h0 : v (t i) i ≠ 0 := fun h => hn (ha.trans (by rw [h,smul_zero]))
      have ht' : t i ∈ L := Submodule.subset_span ⟨⟨i,h0⟩,rfl⟩
      let y := x - a • t i
      have hy : y ∈ segment v i := (segment v i).sub_mem hx ((segment v i).smul_mem _ (ht i))
      have hy0 : v y i = 0 := by
        simp only [y,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,ha,sub_self]
      have hyl : y ∈ L := by
        by_cases he : y = 0
        · rw [he]; exact L.zero_mem
        obtain ⟨j,hj,hj'⟩ := reduce y he
        have hjl : j < i := by
          rcases lt_trichotomy j i with h|h|h
          · exact h
          · exact False.elim (hj' (h.symm ▸ hy0))
          exact False.elim (hj' (hy j h))
        exact ih j hjl y hj hj'
      have hu := L.add_mem hyl (L.smul_mem a ht')
      simpa only [y,sub_add_cancel] using hu
  have hs : ⊤ ≤ L := by
    intro x _
    by_cases h : x = 0
    · rw [h]; exact L.zero_mem
    obtain ⟨i,hx,hv⟩ := reduce x h
    exact all i x hx hv
  exact Module.Free.of_basis (Module.Basis.mk hb hs)

end

theorem sub_free {V : Type} [AddCommGroup V] [Module ℤ V] [Module.Free ℤ V]
    (v : W →ₗ[ℤ] V) (hv : Function.Injective v) : Module.Free ℤ W := by
  let b := Module.Free.chooseBasis ℤ V
  let J := Module.Free.ChooseBasisIndex ℤ V
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk J))
  let c := b.reindex e.symm
  exact free_inside (c.repr.toLinearMap.comp v) (c.repr.injective.comp hv)

end Parafree.Pro.Homology.Kan

end

/-!
## Solving a multiplicative extension problem by exactness in two degrees
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable {D : Type} [AddCommGroup D]

def cob (u : X n → D) (x : X (n+1)) : D :=
  alt (n+2) fun i => u (d i x)

def Cocy (u : X n → D) : Prop := ∀ x : X (n+1), cob u x = 0

def ProductLaw (b : X n → X n → D) (u : X n → D) : Prop :=
  ∀ x y, u (x*y) = u x + u y + b x y

theorem cob_cob (u : X n → D) (x : X (n+2)) : cob (cob u) x = 0 :=
  alt_twice (fun i j => u (d i (d j x))) (fun _ _ h => congrArg u (dd h x)) (n+2)

theorem is_cocy_ab (f : Ab (X n) →+ D) (x : X (n+1)) :
    cob (fun y => f (ab y)) x = f (bd X n (ab x)) := by
  rw [bd_ab,map_alt]
  rfl

theorem cocycle_obstruction {u : X n → D} {b : X n → X n → D}
    (hu : ProductLaw b u)
    (hb : ∀ x y : X (n+1), alt (n+2) (fun i => b (d i x) (d i y)) = 0) :
    ∃ c : Ab (X (n+1)) →+ D, ∀ x, c (ab x) = cob u x := by
  have ha (x y : X (n+1)) : cob u (x*y) = cob u x + cob u y := by
    unfold ProductLaw at hu
    simp only [cob,map_mul,hu,alt_add,hb,add_zero]
  let f : X (n+1) →* Multiplicative D :=
    { toFun := fun x => Multiplicative.ofAdd (cob u x)
      map_one' := by
        have h := ha 1 1
        rw [one_mul] at h
        exact congrArg Multiplicative.ofAdd (add_left_cancel
          ((add_zero (cob u 1)).trans h)).symm
      map_mul' x y := congrArg Multiplicative.ofAdd (ha x y) }
  exact ⟨abHomEquiv _ _ f,fun x => abHomEquiv_apply f x⟩

/-- In a free integral chain complex exact at n+1, the next boundary
admits a partial inverse. No finiteness hypothesis is used. -/
theorem partial_bd [Module.Free ℤ (Ab (X n))] [Module.Free ℤ (Ab (X (n+1)))]
    (h : ExactAt X n) :
    ∃ t : Ab (X (n+1)) →+ Ab (X (n+2)), ∀ x,
      bd X (n+1) (t (bd X (n+1) x)) = bd X (n+1) x := by
  let f := Coeff.overZ (bd X n)
  let a := Coeff.overZ (bd X (n+1))
  have hf : Module.Free ℤ f.range := sub_free f.range.subtype f.range.injective_subtype
  have he (y : Ab (X (n+1))) : f.rangeRestrict y = 0 ↔ y ∈ a.range := by
    constructor
    · intro hy
      exact h y (congrArg Subtype.val hy)
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (bd_bd x)
  obtain ⟨t,ht⟩ := Coeff.split_aux a f.rangeRestrict f.surjective_rangeRestrict he
  exact ⟨t.toAddMonoidHom,ht⟩

theorem correct [Module.Free ℤ (Ab (X n))] [Module.Free ℤ (Ab (X (n+1)))]
    (h : ExactAt X n) (h' : ExactAt X (n+1)) {u : X (n+1) → D}
    {b : X (n+1) → X (n+1) → D} (hu : ProductLaw b u)
    (hb : ∀ x y : X (n+2), alt (n+3) (fun i => b (d i x) (d i y)) = 0) :
    ∃ w, ProductLaw b w ∧ Cocy w := by
  obtain ⟨c,hc⟩ := cocycle_obstruction hu hb
  obtain ⟨t,ht⟩ := partial_bd h
  have hz (x : Ab (X (n+2))) (hx : bd X (n+1) x = 0) : c x = 0 := by
    obtain ⟨y,rfl⟩ := h' x hx
    obtain ⟨z,rfl⟩ := ab_surjective y
    rw [← is_cocy_ab]
    simp only [hc]
    exact cob_cob u z
  let l := c.comp t
  refine ⟨fun x => u x - l (ab x),?_,?_⟩
  · intro x y
    simp only [ab_mul,map_add,hu x y]
    abel
  · intro x
    change alt _ (fun i => u (d i x) - l (ab (d i x))) = 0
    rw [alt_sub]
    change cob u x - cob (fun y => l (ab y)) x = 0
    rw [is_cocy_ab,← hc,show l = c.comp t from rfl,AddMonoidHom.comp_apply,← map_sub]
    exact hz _ (by rw [map_sub,ht,sub_self])

variable {α G : Type} [Group G]

/-- Every closed defect on a free group can be integrated. -/
theorem integrate {b : FreeGroup α → FreeGroup α → D} (hb : Surface.Closed b) :
    ∃ u : FreeGroup α → D, ∀ x y, u (x*y) = u x + u y + b x y := by
  obtain ⟨u,hu⟩ := Central.free_coboundary hb
  refine ⟨fun x => -u x,fun x y => ?_⟩
  change -u (x*y) = -u x + -u y + b x y
  rw [hu]
  abel

end Parafree.Pro.Homology.Kan

end

/-!
## Restrictions to consecutive vertices and the cup product rule
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {A D E : Type} [AddCommGroup A] [AddCommGroup D] [AddCommGroup E]
variable {p r : ℕ}

theorem alt_split (p q : ℕ) (f : ℕ → A) :
    alt (p+q) f = alt p f + (-1 : ℤ)^p • alt q (fun i => f (p+i)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc,alt_succ (p+q),ih,alt_succ q,smul_add,pow_add,mul_smul,add_assoc]

theorem alt_join (g f h : ℕ → A) (hf : alt (p+2) f = 0) (hh : alt (r+2) h = 0)
    (hj : f (p+1) = h 0) (ha : ∀ j, j ≤ p → g j = f j)
    (hb : ∀ i, i ≤ r → g (p+(i+1)) = h (i+1)) :
    alt (p+r+2) g = 0 := by
  rw [alt_tail (r+1),sub_eq_zero] at hh
  rw [alt_succ (p+1),hj,hh] at hf
  have he : alt (r+1) (fun i => g (p+1+i)) = alt (r+1) (fun i => h (i+1)) := by
    apply alt_eq
    intro i hi
    rw [show p+1+i = p+(i+1) by omega,hb i (by omega)]
  rw [show p+r+2 = p+1+(r+1) by omega,alt_split (p+1) (r+1),he,
    alt_eq (n := p+1) (g := f) (f := g) (fun i hi => ha i (by omega))]
  exact hf

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

def offset (i j : ℕ) := i+j

theorem off_valid {a : ℕ} (h : a+p ≤ n) : Valid p n (offset a) :=
  ⟨fun _ _ hle => Nat.add_le_add_left hle _,h⟩

abbrev seg (a k : ℕ) : X n →* X k := res k (offset a)

theorem subseg {a b k : ℕ} (ha : a+p ≤ n) (hb : b+k ≤ p) (x : X n) :
    seg b k (seg a p x) = seg (a+b) k x := by
  unfold seg
  rw [res_comp (off_valid ha) (off_valid hb)]
  exact res_eq (fun _ _ => (Nat.add_assoc _ _ _).symm) x

theorem front_d {i : ℕ} (_hi : i ≤ p+1) (hp : p ≤ n) (x : X (n+1)) :
    seg 0 p (d i x) = d i (seg 0 (p+1) x) := by
  unfold seg d
  rw [res_comp (skip_valid _ _) (off_valid (by omega)),
    res_comp (off_valid (by omega)) (skip_valid _ _)]
  exact res_eq (fun _ _ => by simp [offset]) x

theorem front_before {i : ℕ} (hi : p < i) (hp : p ≤ n) (x : X (n+1)) :
    seg 0 p (d i x) = seg 0 p x := by
  unfold seg d
  rw [res_comp (skip_valid _ _) (off_valid (by omega))]
  exact res_eq (fun j hj => by simp [offset,skip,show j < i by omega]) x

theorem back_after {i : ℕ} (hi : i ≤ p) (hr : p+r ≤ n) (x : X (n+1)) :
    seg p r (d i x) = seg (p+1) r x := by
  unfold seg d
  rw [res_comp (skip_valid _ _) (off_valid hr)]
  apply res_eq
  intro j hj
  change skip i (p+j) = p+1+j
  rw [skip,if_neg (by omega)]
  omega

theorem back_d (i : ℕ) (hr : p+r ≤ n) (x : X (n+1)) :
    seg p r (d (p+i) x) = d i (seg p (r+1) x) := by
  unfold seg d
  rw [res_comp (skip_valid _ _) (off_valid hr),
    res_comp (off_valid (by omega)) (skip_valid _ _)]
  apply res_eq
  intro j hj
  change skip (p+i) (p+j) = p + skip i j
  unfold skip
  split_ifs <;> omega

theorem cup_closed (b : A →+ D →+ E) {u : X p → A} {v : X r → D}
    (hu : Cocy u) (hv : Cocy v) (hn : p+r = n) (x y : X (n+1)) :
    alt (n+2) (fun i => b (u (seg 0 p (d i x))) (v (seg p r (d i y)))) = 0 := by
  subst n
  let f (i : ℕ) := b (u (d i (seg 0 (p+1) x))) (v (seg (p+1) r y))
  let h (i : ℕ) := b (u (seg 0 p x)) (v (d i (seg p (r+1) y)))
  apply alt_join (p := p) (r := r) _ f h
  · let t : A →+ E := AddMonoidHom.mk' (fun a => b a (v (seg (p+1) r y)))
      (fun a a' => by rw [map_add,AddMonoidHom.add_apply])
    have he := congrArg t (hu (seg 0 (p+1) x))
    rw [map_zero,cob,map_alt] at he
    exact he
  · have he := congrArg (b (u (seg 0 p x))) (hv (seg p (r+1) y))
    rw [map_zero,cob,map_alt] at he
    exact he
  · have hf : d (p+1) (seg 0 (p+1) x) = seg 0 p x :=
      (front_d le_rfl (by omega) x).symm.trans (front_before (by omega) (by omega) x)
    have hh : d 0 (seg p (r+1) y) = seg (p+1) r y :=
      (back_d 0 le_rfl y).symm.trans (back_after le_rfl le_rfl y)
    simp only [f,h,hf,hh]
  · intro j hj
    rw [front_d (by omega) (by omega),back_after hj le_rfl]
  · intro i hi
    rw [front_before (by omega) (by omega),back_d _ le_rfl]

end Parafree.Pro.Homology.Kan

end

/-!
## A triangular multiplication law for cochains of successive degrees
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finset

variable {D : Type} [AddCommGroup D] {n : ℕ}

theorem triangle (f : ℕ → ℕ → D) (n : ℕ) :
    (∑ j ∈ Ioo 0 n, ∑ i ∈ Ioo 0 j, f i j) =
    ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo i n, f i j := by
  classical
  calc
    _ = ∑ j ∈ Ioo 0 n, ∑ i ∈ Ioo 0 n, if i < j then f i j else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [mem_filter,mem_Ioo] at *
      omega
    _ = ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 n, if i < j then f i j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [mem_filter,mem_Ioo] at *
      omega

theorem alt_sum (f : ℕ → ℕ → D) (n m : ℕ) :
    alt m (fun j => ∑ i ∈ Ioo 0 n, f j i) = ∑ i ∈ Ioo 0 n, alt m (fun j => f j i) := by
  simp only [alt,Finset.smul_sum]
  exact sum_comm

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]
    (b : D →+ D →+ D) (w : ∀ i, X i → D)

/-- Value of a cochain on the interval with endpoints i,j. -/
def part (x : X n) (i j : ℕ) : D := w (j-i) (seg i (j-i) x)

def defect (n : ℕ) (x y : X n) : D :=
  ∑ i ∈ Ioo 0 n, b (part w x 0 i) (part w y i n)

omit [AddCommGroup D] in
theorem part_seg {i j a r : ℕ} (hj : j ≤ n) (ha : a ≤ r) (hr : r ≤ j-i)
    (hi : i ≤ j) (x : X n) :
    part w (seg i (j-i) x) a r = part w x (i+a) (i+r) := by
  unfold part
  rw [subseg (show i + (j-i) ≤ n by omega) (show a + (r-a) ≤ j-i by omega),
    show i+r-(i+a) = r-a by omega]

theorem internal_defect {i j : ℕ} (h : i < j) (hj : j ≤ n) (x y : X n) :
    defect b w (j-i) (seg i (j-i) x) (seg i (j-i) y) =
      ∑ k ∈ Ioo i j, b (part w x i k) (part w y k j) := by
  unfold defect
  apply sum_bij (fun k _ => i+k)
  · intro k hk
    simp only [mem_Ioo] at *
    omega
  · intro k _ l _ he
    exact Nat.add_left_cancel he
  · intro k hk
    simp only [mem_Ioo] at *
    exact ⟨k-i,⟨by omega,by omega⟩,by omega⟩
  · intro k hk
    rw [mem_Ioo] at hk
    rw [part_seg w hj (Nat.zero_le k) hk.2.le h.le,
      part_seg w hj hk.2.le le_rfl h.le,add_zero,Nat.add_sub_of_le h.le]

def ValidTo (n : ℕ) : Prop :=
  ∀ k, 0 < k → k < n →
    w k 1 = 0 ∧ Cocy (w k) ∧ ProductLaw (defect b w k) (w k)

theorem part_mul (hw : ValidTo b w n) {i j : ℕ} (h : i < j) (hj : j ≤ n)
    (hlt : j-i < n) (x y : X n) :
    part w (x*y) i j = part w x i j + part w y i j +
      ∑ k ∈ Ioo i j, b (part w x i k) (part w y k j) := by
  change w (j-i) (seg i (j-i) (x*y)) = _
  rw [map_mul,(hw _ (by omega) hlt).2.2,internal_defect b w h hj]
  rfl

theorem defect_cocycle (hb : ∀ x y z, b (b x y) z = b x (b y z)) (hw : ValidTo b w n) :
    Surface.Closed (defect b w n) := by
  intro x y z
  let f (i j : ℕ) := b (part w x 0 i) (b (part w y i j) (part w z j n))
  have hl : defect b w n (x*y) z = defect b w n x z + defect b w n y z +
      ∑ j ∈ Ioo 0 n, ∑ i ∈ Ioo 0 j, f i j := by
    unfold defect
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_Ioo] at hj
    rw [part_mul b w hw hj.1 hj.2.le (by omega)]
    simp only [map_add,AddMonoidHom.add_apply]
    congr 1
    let t : D →+ D := AddMonoidHom.mk' (fun d => b d (part w z j n))
      (fun a c => by rw [map_add,AddMonoidHom.add_apply])
    change t (∑ i ∈ Ioo 0 j, b (part w x 0 i) (part w y i j)) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => hb _ _ _
  have hr : defect b w n x (y*z) = defect b w n x y + defect b w n x z +
      ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo i n, f i j := by
    unfold defect
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_Ioo] at hi
    rw [part_mul b w hw hi.2 le_rfl (by omega)]
    simp only [map_add,map_sum,f]
  rw [hl,hr,triangle]
  abel

theorem defect_boundary (hw : ValidTo b w n) (x y : X (n+1)) :
    alt (n+2) (fun j => defect b w n (d j x) (d j y)) = 0 := by
  unfold defect
  rw [alt_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [mem_Ioo] at hi
  have ha := (hw i hi.1 hi.2).2.1
  have hc := (hw (n-i) (by omega) (by omega)).2.1
  simp only [part,Nat.sub_zero]
  exact cup_closed b ha hc (by omega) x y

end Parafree.Pro.Homology.Kan

end

/-!
## Extending a character on π₂ to all finite cochain degrees
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finset

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable {D : Type} [AddCommGroup D] (b : D →+ D →+ D)

theorem defect_lower {w w' : ∀ i, X i → D} (h : ∀ j, j < n → w' j = w j) :
    defect b w' n = defect b w n := by
  funext x y
  apply sum_congr rfl
  intro i hi
  rw [mem_Ioo] at hi
  simp only [part,Nat.sub_zero,h i hi.2,h (n-i) (by omega)]

theorem defect_one {w : ∀ i, X i → D} (h : ValidTo b w n) :
    defect b w n 1 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [mem_Ioo] at hi
  simp only [part,Nat.sub_zero,map_one,(h i hi.1 hi.2).1,map_zero,AddMonoidHom.zero_apply]

theorem extend_valid {w : ∀ i, X i → D} {u : X n → D} (hw : ValidTo b w n)
    (hu : ProductLaw (defect b w n) u) (hc : Cocy u) :
    ValidTo b (Function.update w n u) (n+1) := by
  intro i hi hi'
  have he : defect b (Function.update w n u) i = defect b w i :=
    defect_lower b (fun j hj => Function.update_of_ne (by omega) _ _)
  rw [he]
  by_cases hn : i = n
  · subst i
    rw [Function.update_self]
    refine ⟨?_,hc,hu⟩
    have h := hu 1 1
    rw [one_mul,defect_one b hw,add_zero] at h
    exact (add_left_cancel ((add_zero (u 1)).trans h)).symm
  rw [Function.update_of_ne hn]
  exact hw i hi (by omega)

def seed (p : Paths X) (f : GroupAt X 0 →+ D) (x : X 1) := f (p.toClass (ab x))

theorem seed_cocy (p : Paths X) (f : GroupAt X 0 →+ D) : Cocy (seed p f) := by
  intro x
  exact (is_cocy_ab (f.comp p.toClass) x).trans
    ((congrArg f (p.toClass_bd _)).trans (map_zero f))

theorem first_valid (p : Paths X) (f : GroupAt X 0 →+ D) :
    ∃ w : ∀ i, X i → D, ValidTo b w 2 ∧ w 1 = seed p f := by
  let w : ∀ i, X i → D := fun _ _ => 0
  refine ⟨Function.update w 1 (seed p f),?_,Function.update_self _ _ _⟩
  apply extend_valid b (fun i hi hi' => False.elim (by omega)) _ (seed_cocy p f)
  intro x y
  have he : Ioo (0 : ℕ) 1 = ∅ := by ext i; simp; omega
  simp [defect,seed,he]

variable {α G : Type} [Group G] {μ : α → G}

theorem extend_defect {w : ∀ i, Loop μ i → D}
    (hb : ∀ x y z, b (b x y) z = b x (b y z))
    (hw : ValidTo b w (n+2)) (h : ExactAt (Loop μ) (n+1))
    (h' : ExactAt (Loop μ) (n+2)) :
    ∃ u, ProductLaw (defect b w (n+2)) u ∧ Cocy u := by
  have hf : Module.Free ℤ (Ab (Loop μ (n+1))) := Central.freeAb _
  have hf' : Module.Free ℤ (Ab (Loop μ (n+2))) := Central.freeAb _
  obtain ⟨u,hu⟩ := integrate (defect_cocycle b w hb hw)
  exact correct h h' (u := u) hu (defect_boundary b w hw)

theorem series (hb : ∀ x y z, b (b x y) z = b x (b y z))
    (h : ∀ n : ℕ, 1 ≤ n → ExactAt (Loop μ) n)
    (p : Paths (Loop μ)) (f : GroupAt (Loop μ) 0 →+ D) (m : ℕ) :
    ∃ w : ∀ i, Loop μ i → D, ValidTo b w (m+2) ∧ w 1 = seed p f := by
  induction m with
  | zero => exact first_valid b p f
  | succ m ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨u,hu,hc⟩ := extend_defect b hb hw (h _ (by omega)) (h _ (by omega))
    exact ⟨Function.update w (m+2) u,extend_valid b hw hu hc,
      (Function.update_of_ne (by omega : 1 ≠ m+2) _ _).trans he⟩

end Parafree.Pro.Homology.Kan

end

/-!
## Evaluation of closed cochains on Moore homotopy classes
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finset
open scoped commutatorElement

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

def FrontZero (x : X n) : Prop := ∀ i, i < n → seg 0 i x = 1

theorem front_zero {x : X (n+1)} (hx : x ∈ Z X (n+1)) : FrontZero x := by
  intro i hi
  rw [← front_before (show i < n+1 from hi) (by omega : i ≤ n) x,
    mem_Z.mp hx _ le_rfl,map_one]

theorem back_zero {x : X (n+1)} (hx : x ∈ Z X (n+1))
    {i j : ℕ} (hi : 0 < i) (hj : i+j ≤ n+1) : seg i j x = 1 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [← back_after (i := 0) (Nat.zero_le _) (by omega : i+j ≤ n) x,
      mem_Z.mp hx 0 (by omega),map_one]

theorem FrontZero.mul {x y : X n} (h : FrontZero x) (h' : FrontZero y) : FrontZero (x*y) :=
  fun i hi => by rw [map_mul,h i hi,h' i hi,mul_one]

theorem FrontZero.inv {x : X n} (h : FrontZero x) : FrontZero x⁻¹ :=
  fun i hi => by rw [map_inv,h i hi,inv_one]

variable {D : Type} [AddCommGroup D] {b : D →+ D →+ D} {w : ∀ i, X i → D}
    {m : ℕ} (hw : ValidTo b w m)

include hw in
theorem part_empty {x : X n} (h : FrontZero x) (hn : n ≤ m) {i : ℕ} (hi : 0 < i)
    (hi' : i < n) : part w x 0 i = 0 := by
  rw [part,Nat.sub_zero,h i hi',(hw i hi (hi'.trans_le hn)).1]

include hw in
theorem front_add (hn : n < m) (hp : 0 < n) {x : X n} (hx : FrontZero x) (y : X n) :
    w n (x*y) = w n x + w n y := by
  rw [(hw n hp hn).2.2,defect]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro i hi
  rw [mem_Ioo] at hi
  rw [part_empty hw hx hn.le hi.1 hi.2,map_zero,AddMonoidHom.zero_apply]

include hw in
theorem front_inv (hn : n < m) (hp : 0 < n) {x : X n} (hx : FrontZero x) :
    w n x⁻¹ = -(w n x) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← front_add hw hn hp hx.inv,inv_mul_cancel,(hw n hp hn).1])

include hw in
theorem front_comm (hn : n < m) (hp : 0 < n) {x y : X n} (hz : FrontZero ⁅x,y⁆) :
    w n ⁅x,y⁆ = defect b w n x y - defect b w n y x := by
  have he := front_add hw hn hp hz (y*x)
  rw [show ⁅x,y⁆ * (y*x) = x*y by simp [commutatorElement_def,mul_assoc],
    (hw n hp hn).2.2,(hw n hp hn).2.2] at he
  have hc := eq_sub_of_add_eq he.symm
  rw [hc]
  abel

theorem cocycle_N {u : X n → D} (hu : Cocy u) (h₁ : u 1 = 0) {x : X n}
    (hx : x ∈ B X n) : u x = 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_B.mp hx
  have he := hu y
  rw [cob,alt_first (n := n+1) (by
    intro i hi
    rw [hy i (by omega),h₁])] at he
  exact he

def sphereHom (hn : n+1 < m) (hw : ValidTo b w m) : Additive (Z X (n+1)) →+ D :=
  AddMonoidHom.mk' (fun x => w (n+1) x.toMul.val)
    (fun x _ => front_add hw hn (Nat.succ_pos _) (front_zero x.toMul.property) _)

abbrev projClass : Additive (Z X (n+1)) →+ GroupAt X n := MonoidHom.toAdditive cls

theorem projClass_surj : Function.Surjective (projClass (X := X) (n := n)) := by
  intro x
  obtain ⟨y,hy⟩ := cls_surj x.toMul
  exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩

def descendClass (v : Additive (Z X (n+1)) →+ D)
    (hv : ∀ x, projClass x = 0 → v x = 0) : GroupAt X n →+ D :=
  projClass.liftOfSurjective projClass_surj ⟨v,fun {x} hx => hv x hx⟩

theorem descendClass_val (v : Additive (Z X (n+1)) →+ D)
    (hv : ∀ x, projClass x = 0 → v x = 0) (x : Z X (n+1)) :
    descendClass v hv (Additive.ofMul (cls x)) = v (Additive.ofMul x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (Additive.ofMul x)

theorem detector (hn : n+1 < m) (hw : ValidTo b w m) :
    ∃ t : GroupAt X n →+ D, ∀ x : Z X (n+1), t (Additive.ofMul (cls x)) = w (n+1) x.val := by
  let v := sphereHom hn hw
  have hv (x : Additive (Z X (n+1))) (hx : projClass x = 0) : v x = 0 :=
    cocycle_N (hw _ (Nat.succ_pos n) hn).2.1 (hw _ (Nat.succ_pos n) hn).1
      ((cls_one (x := x.toMul)).mp (congrArg Additive.toMul hx))
  exact ⟨descendClass v hv,descendClass_val v hv⟩

end Parafree.Pro.Homology.Kan

end

/-!
## An explicit Samelson cycle with a one-dimensional second input
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

def stretch (n i : ℕ) : X 1 →* X n := res n (step i)

theorem constant_zero (k : ℕ) (y : Z X 1) (f : ℕ → ℕ) {i : ℕ}
    (h : ∀ j, j ≤ k → f j = i) (hi : i ≤ 1) : res k f y.val = 1 := by
  let g : ℕ → ℕ := fun _ => 0
  have hg : Valid k 0 g := ⟨fun _ _ _ => le_rfl,le_rfl⟩
  let t := 1-i
  have he : skip t 0 = i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  have hv : res k f y.val = res k g (d t y.val) := by
    rw [d,res_comp (skip_valid _ _) hg]
    exact res_eq (fun j hj => (h _ hj).trans he.symm) _
  rw [hv,mem_Z.mp y.property t (by unfold t; omega),map_one]

theorem stretch_first (n : ℕ) (y : Z X 1) : stretch n 0 y.val = 1 :=
  constant_zero n y _ (i := 1) (fun _ _ => if_neg (Nat.not_lt_zero _)) le_rfl

theorem stretch_last (n : ℕ) (y : Z X 1) : stretch n (n+1) y.val = 1 :=
  constant_zero n y _ (i := 0) (fun _ hj => if_pos (by omega)) (by decide)

theorem d_stretch (i j : ℕ) (y : X 1) :
    d i (stretch (n+1) (j+1) y) = if i ≤ j then stretch n j y else stretch n (j+1) y := by
  unfold d stretch
  rw [res_comp (step_valid _ _) (skip_valid _ _)]
  split <;> apply res_eq <;> intro k hk <;>
    simp only [Function.comp_apply,step,skip] <;> split_ifs <;> omega

variable (x : Z X (n+1)) (y : Z X 1)

def side (j : ℕ) : X (n+1) := ⁅x.val,stretch (n+1) j y.val⁆

def piece (i : ℕ) : X (n+2) := ⁅s i x.val,stretch (n+2) (i+1) y.val⁆

theorem face_piece {i : ℕ} (hi : i ≤ n+1) (j : ℕ) (hj : j ≤ n+2) :
    d j (piece x y i) =
      if j = i ∨ j = i+1 then side x y j else 1 := by
  rw [piece,map_commutatorElement,d_stretch]
  by_cases h : j = i
  · subst j
    rw [ds hi,if_pos le_rfl,if_pos (Or.inl rfl)]
    rfl
  by_cases h' : j = i+1
  · subst j
    rw [ds' hi,if_neg (by omega),if_pos (Or.inr rfl)]
    rfl
  rw [if_neg (show ¬ (j = i ∨ j = i+1) by omega)]
  by_cases hlt : j < i
  · cases i with
    | zero => omega
    | succ i =>
      rw [ds_lt (by omega : j ≤ i) (by omega),mem_Z.mp x.property _ (by omega),map_one]
      simp
  cases j with
  | zero => omega
  | succ j =>
    rw [ds_gt (by omega : i < j) (by omega),mem_Z.mp x.property _ (by omega),map_one]
    simp

def run : ℕ → X (n+2)
  | 0 => 1
  | k+1 => run k * piece x y k ^ ((-1 : ℤ)^k)

theorem run_face (k : ℕ) (hk : k ≤ n+2) (j : ℕ) (hj : j ≤ n+2) :
    d j (run x y k) = if j = k then side x y j ^ (-((-1 : ℤ)^k)) else 1 := by
  induction k with
  | zero =>
    rw [run,map_one]
    split
    · subst j
      simp [side,stretch_first]
    rfl
  | succ k ih =>
    rw [run,map_mul,map_zpow,ih (by omega),face_piece _ _ (by omega) _ hj]
    by_cases h : j = k
    · subst j
      rw [if_pos rfl,if_pos (Or.inl rfl),if_neg (by omega),zpow_neg,inv_mul_cancel]
    by_cases he : j = k+1
    · rw [if_neg h,if_pos (Or.inr he),if_pos he,one_mul,pow_succ,mul_neg_one,neg_neg]
    rw [if_neg h,if_neg (show ¬(j = k ∨ j = k+1) by omega),if_neg he,one_zpow,mul_one]

/-- The alternating product over all shuffles of type (n+1,1). -/
def bracket : Z X (n+2) :=
  ⟨run x y (n+2),mem_Z.mpr fun j hj => by
    rw [run_face _ _ _ le_rfl j hj]
    split
    · subst j
      simp [side,stretch_last]
    rfl⟩

end Parafree.Pro.Homology.Kan

end

/-!
## Vanishing on proper end intervals of a shuffle
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable (x : Z X (n+1)) (y : Z X 1)

theorem omit_end {k : ℕ} {f : ℕ → ℕ} (h : Valid k n f) : res k f x.val = 1 := by
  have he : res k f x.val = res k f (d (n+1) x.val) := by
    rw [d,res_comp (skip_valid _ _) h]
    apply res_eq
    intro i hi
    rw [Function.comp_apply,skip,if_pos (Nat.lt_succ_of_le (h.le hi))]
  rw [he,mem_Z.mp x.property _ le_rfl,map_one]

theorem omit_start {k : ℕ} {f : ℕ → ℕ} (h : Valid k (n+1) f) (h₀ : 0 < f 0) :
    res k f x.val = 1 := by
  let g (j : ℕ) := f j - 1
  have hg : Valid k n g := by
    refine ⟨fun _ _ hij => Nat.sub_le_sub_right (h.1 hij) _,?_⟩
    have := h.2
    unfold g
    omega
  have he : res k f x.val = res k g (d 0 x.val) := by
    rw [d,res_comp (skip_valid _ _) hg]
    apply res_eq
    intro i hi
    have := h.1 (Nat.zero_le i)
    simp only [Function.comp_apply,skip,g]
    split <;> omega
  rw [he,mem_Z.mp x.property 0 (Nat.zero_le _),map_one]

theorem front_s {i j : ℕ} (hi : i ≤ n+1) (hj : j ≤ n+1) :
    seg 0 j (s i x.val) = if i = n+1 ∧ j = n+1 then
      res j id x.val else 1 := by
  unfold s seg
  rw [res_comp (dup_valid hi) (off_valid (by omega : 0+j ≤ n+2))]
  split
  · next he =>
      apply res_eq
      intro a ha
      simp only [Function.comp_apply,offset,id_eq]
      unfold dup
      split <;> omega
  · apply omit_end
    refine ⟨(dup_valid hi).1.comp (off_valid (a := 0) (p := j)
      (n := n+2) (by omega)).1,?_⟩
    simp only [Function.comp_apply,offset]
    unfold dup
    split <;> omega

theorem back_s {i j : ℕ} (hi : i ≤ n+1) (hj : 0 < j) (hj' : j < n+2) :
    seg j (n+2-j) (s i x.val) = if i = 0 ∧ j = 1 then
      res (n+2-j) id x.val else 1 := by
  unfold s seg
  rw [res_comp (dup_valid hi) (off_valid (by omega : j+(n+2-j) ≤ n+2))]
  split
  · apply res_eq
    intro a ha
    simp only [Function.comp_apply,offset,id_eq]
    unfold dup
    split <;> omega
  · apply omit_start _ ((dup_valid hi).comp (off_valid (by omega)))
    simp only [Function.comp_apply,offset]
    unfold dup
    split <;> omega

theorem first_edge : seg 0 1 (stretch (n+2) 1 y.val) = y.val := by
  unfold seg stretch
  rw [res_comp (step_valid _ _) (off_valid (by omega : 0+1 ≤ n+2))]
  apply res_id
  intro i hi
  simp only [Function.comp_apply,offset]
  unfold step
  split <;> omega

theorem last_edge : seg (n+1) 1 (stretch (n+2) (n+2) y.val) = y.val := by
  unfold seg stretch
  rw [res_comp (step_valid _ _) (off_valid (by omega : n+1+1 ≤ n+2))]
  apply res_id
  intro i hi
  simp only [Function.comp_apply,offset]
  unfold step
  split <;> omega

theorem piece_front {i : ℕ} (hi : i ≤ n+1) : FrontZero (piece x y i) := by
  intro j hj
  rw [piece,map_commutatorElement,front_s _ hi (by omega)]
  split
  · next he =>
      have hz : seg 0 j (stretch (n+2) (i+1) y.val) = 1 := by
        unfold seg stretch
        rw [res_comp (step_valid _ _) (off_valid (by omega : 0+j ≤ n+2))]
        apply constant_zero j y _ (i := 0) _ (by decide)
        intro k hk
        simp only [Function.comp_apply,offset]
        unfold step
        split <;> omega
      rw [hz]
      simp
  · simp

end Parafree.Pro.Homology.Kan

end

/-!
## Detection of the Samelson cycle by a graded commutator
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finset

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable (x : Z X (n+1)) (y : Z X 1)
    {D : Type} [AddCommGroup D] {b : D →+ D →+ D} {w : ∀ i, X i → D}
    {m : ℕ} (hw : ValidTo b w m) (hm : n+2 < m)

include hw hm in
theorem left_defect {i : ℕ} (hi : i ≤ n+1) :
    defect b w (n+2) (s i x.val) (stretch (n+2) (i+1) y.val) =
      if i = n+1 then b (w (n+1) x.val) (w 1 y.val) else 0 := by
  unfold defect
  rw [sum_eq_single (n+1)]
  · unfold part
    rw [Nat.sub_zero,show n+2-(n+1) = 1 by omega,front_s _ hi le_rfl]
    by_cases h : i = n+1
    · subst i
      rw [if_pos ⟨rfl,rfl⟩,if_pos rfl,res_id (f := id) (fun _ _ => rfl) x.val,last_edge (n := n) y]
    rw [if_neg (fun h' => h h'.1),if_neg h,(hw (n+1) (by omega) (by omega)).1,
      map_zero,AddMonoidHom.zero_apply]
  · intro j hj hne
    rw [mem_Ioo] at hj
    rw [part,Nat.sub_zero,front_s _ hi (by omega),if_neg (fun h => hne h.2),
      (hw j hj.1 (by omega)).1,map_zero,AddMonoidHom.zero_apply]
  · intro hn
    exact False.elim (hn (mem_Ioo.mpr ⟨by omega,by omega⟩))

include hw hm in
theorem right_defect {i : ℕ} (hi : i ≤ n+1) :
    defect b w (n+2) (stretch (n+2) (i+1) y.val) (s i x.val) =
      if i = 0 then b (w 1 y.val) (w (n+1) x.val) else 0 := by
  unfold defect
  rw [sum_eq_single 1]
  · unfold part
    rw [Nat.sub_zero,back_s _ hi (by decide : 0 < 1) (by omega)]
    by_cases h : i = 0
    · subst i
      rw [if_pos ⟨rfl,rfl⟩,if_pos rfl,show n+2-1 = n+1 by omega,res_id (f := id) (fun _ _ => rfl) x.val,
        first_edge (n := n) y]
    rw [if_neg (fun h' => h h'.1),if_neg h,(hw (n+2-1) (by omega) (by omega)).1,map_zero]
  · intro j hj hne
    rw [mem_Ioo] at hj
    unfold part
    rw [back_s _ hi hj.1 hj.2,if_neg (fun h => hne h.2),(hw _ (by omega) (by omega)).1,
      map_zero]
  · intro hn
    exact False.elim (hn (mem_Ioo.mpr ⟨by omega,by omega⟩))

include hw hm in
theorem piece_value {i : ℕ} (hi : i ≤ n+1) :
    w (n+2) (piece x y i) =
      (if i = n+1 then b (w (n+1) x.val) (w 1 y.val) else 0) -
      (if i = 0 then b (w 1 y.val) (w (n+1) x.val) else 0) := by
  exact (front_comm hw hm (by omega) (piece_front x y hi)).trans
    (congrArg₂ (· - ·) (left_defect x y hw hm hi) (right_defect x y hw hm hi))

theorem sign_cases (i : ℕ) : (-1 : ℤ)^i = 1 ∨ (-1 : ℤ)^i = -1 := by
  induction i with
  | zero => exact Or.inl (pow_zero _)
  | succ i ih =>
    rw [pow_succ,mul_neg_one]
    rcases ih with h|h <;> simp [h]

theorem run_front {k : ℕ} (hk : k ≤ n+2) : FrontZero (run x y k) := by
  induction k with
  | zero => exact fun _ _ => map_one _
  | succ k ih =>
    rw [run]
    apply (ih (by omega)).mul
    rcases sign_cases k with h|h
    · rw [h,zpow_one]; exact piece_front x y (by omega)
    rw [h,zpow_neg_one]; exact (piece_front x y (by omega)).inv

include hw hm in
theorem run_value {k : ℕ} (hk : k ≤ n+2) :
    w (n+2) (run x y k) = alt k (fun i => w (n+2) (piece x y i)) := by
  induction k with
  | zero => rw [run,alt_zero,(hw _ (by omega) hm).1]
  | succ k ih =>
    rw [run,front_add hw hm (by omega) (run_front x y (by omega)),ih (by omega),alt_succ]
    rcases sign_cases k with h|h
    · rw [h,zpow_one,one_smul]
    rw [h,zpow_neg_one,neg_smul,one_smul,
      front_inv hw hm (by omega) (piece_front x y (by omega))]

include hw hm in
theorem bracket_value :
    w (n+2) (bracket x y).val =
      (-1 : ℤ)^(n+1) • b (w (n+1) x.val) (w 1 y.val) -
        b (w 1 y.val) (w (n+1) x.val) := by
  change w (n+2) (run x y (n+2)) = _
  rw [run_value x y hw hm le_rfl,alt_succ (n+1),piece_value x y hw hm le_rfl,
    if_pos rfl,if_neg (by omega : n+1 ≠ 0),sub_zero]
  have h0 : alt (n+1) (fun i => w (n+2) (piece x y i)) =
      -b (w 1 y.val) (w (n+1) x.val) := by
    rw [alt_first, piece_value x y hw hm (by omega : 0 ≤ n+1),if_neg (by omega : 0 ≠ n+1),
      if_pos rfl,zero_sub]
    intro i hi
    rw [piece_value x y hw hm (by omega : i+1 ≤ n+1),if_neg (by omega),if_neg (by omega),sub_zero]
  rw [h0,add_comm,sub_eq_add_neg]

end Parafree.Pro.Homology.Kan

end

/-!
## Detecting iterated brackets by two coordinates
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Family Finsupp

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

/-- Multiplication of matrices with zero first column. -/
def pairMul : (ℚ × ℚ) →+ (ℚ × ℚ) →+ (ℚ × ℚ) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x.1*y.2,x.2*y.2))
    (fun y z => by simp [mul_add])) (fun x y => by
      apply AddMonoidHom.ext
      intro z
      simp [add_mul])

theorem pair_eval (x y : ℚ × ℚ) : pairMul x y = (x.1*y.2,x.2*y.2) := rfl

theorem pair_assoc (x y z : ℚ × ℚ) : pairMul (pairMul x y) z = pairMul x (pairMul y z) := by
  simp [pair_eval,mul_assoc]

def iter (x y : Z X 1) : (i : ℕ) → Z X (i+1)
  | 0 => x
  | i+1 => bracket (iter x y i) y

def amount : ℕ → ℚ
  | 0 => 1
  | i+1 => (-1 : ℤ)^(i+1) • amount i

theorem amount_ne (i : ℕ) : amount i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih => exact fun h => ih (sign_zero (i+1) h)

theorem iter_eval {w : ∀ i, X i → ℚ × ℚ} {m : ℕ} (hw : ValidTo pairMul w m)
    (x y : Z X 1) (r : ℚ) (hx : w 1 x.val = (r,0)) (hy : w 1 y.val = (0,1))
    (n : ℕ) (hn : n+1 < m) :
    w (n+1) (iter x y n).val = (amount n * r,0) := by
  induction n with
  | zero => simpa only [iter,amount,one_mul] using hx
  | succ n ih =>
    rw [iter,bracket_value _ _ hw hn,ih (by omega),hy,pair_eval,pair_eval,amount]
    simp [mul_assoc]

def code (i : Bits) : Bits
  | 0 => false
  | n+1 => i n

def extra : Bits := fun _ => true

theorem code_inj : Function.Injective code := fun _ _ h => funext fun n => congrFun h (n+1)
theorem code_ne (i : Bits) : code i ≠ extra := fun h => Bool.false_ne_true (congrFun h 0)

def indexPair (i : Bits) : (Bits →₀ ℚ) →+ (ℚ × ℚ) :=
  AddMonoidHom.mk' (fun v => (v (code i),v extra)) fun _ _ => rfl

variable {α G : Type} [Group G] {μ : α → G}

theorem separate (p : Paths (Loop μ)) (h : ∀ n : ℕ, 1 ≤ n → ExactAt (Loop μ) n)
    (u : GroupAt (Loop μ) 0 →+ (Bits →₀ ℚ)) (hu : Function.Surjective u) (n : ℕ) :
    ∃ z : Bits → GroupAt (Loop μ) n, ∀ i j, i ≠ j →
      ∃ f : GroupAt (Loop μ) n →ₗ[ℤ] ℚ, f (z i) ≠ f (z j) := by
  classical
  have he (i : Bits) : ∃ x : Z (Loop μ) 1, u (Additive.ofMul (cls x)) = single i 1 := by
    obtain ⟨v,hv⟩ := hu (single i 1)
    obtain ⟨x,hx⟩ := cls_surj v.toMul
    exact ⟨x,by rw [hx]; exact hv⟩
  choose x hx using he
  let y := x extra
  refine ⟨fun i => Additive.ofMul (cls (iter (x (code i)) y n)),?_⟩
  intro i j hij
  let a := (indexPair i).comp u
  obtain ⟨w,hw,hw₁⟩ := series pairMul pair_assoc h p a n
  have hv (k : Bits) : w 1 (x k).val = ((single k (1 : ℚ)) (code i),
      (single k (1 : ℚ)) extra) := by
    rw [hw₁,seed,p.toClass_ab,p.transport_cycle]
    change indexPair i (u (Additive.ofMul (cls (x k)))) = _
    rw [hx]
    rfl
  have hi : w 1 (x (code i)).val = (1,0) := by
    rw [hv,single_eq_same,single_eq_of_ne (code_ne i).symm]
  have hj : w 1 (x (code j)).val = (0,0) := by
    rw [hv,single_eq_of_ne (code_inj.ne hij),single_eq_of_ne (code_ne j).symm]
  have hy : w 1 y.val = (0,1) := by
    rw [show y = x extra from rfl,hv,single_eq_of_ne (code_ne i),single_eq_same]
  obtain ⟨t,ht⟩ := detector (n := n) (show n+1 < n+2 by omega) hw
  refine ⟨Coeff.overZ ((AddMonoidHom.fst ℚ ℚ).comp t),?_⟩
  change (t (Additive.ofMul (cls (iter (x (code i)) y n)))).1 ≠
    (t (Additive.ofMul (cls (iter (x (code j)) y n)))).1
  rw [ht,ht,iter_eval hw _ _ _ hi hy n (by omega),iter_eval hw _ _ _ hj hy n (by omega),
    mul_one,mul_zero]
  exact amount_ne n

end Parafree.Pro.Homology.Kan

end

/-!
## Rational dimensions in all degrees in the loop model
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Cardinal Simultaneous Family

variable {G α : Type} [Group G]

theorem vertex_bound (h : #G ≤ Simultaneous.continuum) (n : ℕ) :
    #(Vertex G n) ≤ Simultaneous.continuum := by
  apply (mk_le_of_injective (Subtype.val_injective : Function.Injective
    (Subtype.val : Vertex G n → ℕ → G))).trans
  rw [mk_arrow,lift_id,mk_nat]
  apply (power_le_power_right h).trans
  rw [continuum_eq,← power_mul,lift_id,aleph0_mul_aleph0]

theorem group_bound (μ : α → G) [Countable α] (h : #G ≤ Simultaneous.continuum) (n : ℕ) :
    #(Loop μ n) ≤ Simultaneous.continuum := by
  classical
  have hc : Finite (Cut n) := cut_card_le n
  let f : Vertex G n ⊕ α × Cut n → Generator μ n :=
    Sum.elim Generator.bar (fun z => .disk z.1 z.2)
  have hf : Function.Surjective f := by
    intro t
    cases t with
    | bar v => exact ⟨Sum.inl v,rfl⟩
    | disk a t => exact ⟨Sum.inr (a,t),rfl⟩
  have hv : #(Generator μ n) ≤ Simultaneous.continuum := by
    refine (mk_le_of_surjective hf).trans ?_
    rw [mk_sum,lift_id,lift_id]
    exact (add_le_add (vertex_bound h n) (mk_le_aleph0.trans uncountable.le)).trans
      (Cardinal.add_eq_self uncountable.le).le
  exact (mk_le_of_injective (FreeGroup.toWord_injective (α := Generator μ n))).trans
    ((mk_list_le_max _).trans (max_le uncountable.le
      (mk_times uncountable.le hv (mk_le_aleph0.trans uncountable.le))))

theorem higher_bound (α : Type) [Countable α] (n : ℕ) :
    #(higher α n) ≤ Simultaneous.continuum := by
  refine (mk_le_of_surjective (projClass_surj (X := space α) (n := n))).trans ?_
  change #(Z (space α) (n+1)) ≤ _
  exact (mk_subtype_le (fun x => x ∈ Z (space α) (n+1))).trans
    (group_bound _ (completion_bound α) _)

/-- The n-th term is the group in space degree n+2. The proof uses
a detected family of iterated brackets and an upper bound on simplices. -/
theorem rational_homotopy (α : Type) [Finite α] [Nontrivial α] (n : ℕ) :
    Whitehead.Large (higher α n) := by
  obtain ⟨e⟩ := orr_pi_two α
  obtain ⟨_,u,_,_,hu⟩ := integral α
  let t := u.toAddMonoidHom.comp e.symm.toAddMonoidHom
  obtain ⟨p⟩ := paths_of_connected (orr_connected α)
  obtain ⟨z,hz⟩ := separate p (orr_exact α) t (hu.comp e.symm.surjective) n
  exact Whitehead.large (higher_bound α n) z hz

end Parafree.Pro.Homology.Kan

end
