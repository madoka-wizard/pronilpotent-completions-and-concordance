module

public import Parafree.HmlSimplicialGroups
public import Parafree.HmlSurface
public import Parafree.HmlUpper
public import Parafree.ProTests
public import Parafree.HmlChange
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Alternating sums on an interval and double face cancellation
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {A D : Type} [AddCommGroup A] [AddCommGroup D] {n i : ℕ}

def alt (n : ℕ) (f : ℕ → A) : A := ∑ j ∈ Finset.range n, (-1 : ℤ)^j • f j

@[simp] theorem alt_zero (f : ℕ → A) : alt 0 f = 0 := by simp [alt]

theorem alt_succ (n : ℕ) (f : ℕ → A) :
    alt (n+1) f = alt n f + (-1 : ℤ)^n • f n :=
  Finset.sum_range_succ _ _

theorem alt_tail (n : ℕ) (f : ℕ → A) :
    alt (n+1) f = f 0 - alt n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [alt_succ]
  | succ n ih =>
    rw [alt_succ (n+1),ih,alt_succ n,pow_succ,mul_neg_one,neg_smul]
    abel

theorem alt_eq {f g : ℕ → A} (h : ∀ i, i < n → f i = g i) : alt n f = alt n g :=
  Finset.sum_congr rfl fun i hi => by rw [h _ (Finset.mem_range.mp hi)]

theorem alt_vanish {f : ℕ → A} (h : ∀ i, i < n → f i = 0) : alt n f = 0 :=
  Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi),smul_zero]

theorem alt_first {f : ℕ → A} (h : ∀ i, i < n → f (i+1) = 0) :
    alt (n+1) f = f 0 := by
  rw [alt_tail,alt_vanish h,sub_zero]

theorem alt_last {f : ℕ → A} (h : ∀ i, i < n → f i = 0) :
    alt (n+1) f = (-1 : ℤ)^n • f n := by
  rw [alt_succ,alt_vanish h,zero_add]

theorem alt_add (n : ℕ) (f g : ℕ → A) :
    alt n (fun i => f i + g i) = alt n f + alt n g := by
  simp only [alt,smul_add,Finset.sum_add_distrib]

theorem alt_sub (n : ℕ) (f g : ℕ → A) :
    alt n (fun i => f i - g i) = alt n f - alt n g := by
  simp only [alt,smul_sub,Finset.sum_sub_distrib]

theorem map_alt (p : A →+ D) (n : ℕ) (f : ℕ → A) :
    p (alt n f) = alt n (fun i => p (f i)) := by
  simp only [alt,map_sum,map_zsmul]

theorem alt_zsmul (a : ℤ) (n : ℕ) (f : ℕ → A) :
    alt n (fun i => a • f i) = a • alt n f := by
  simp only [alt,Finset.smul_sum,smul_comm a]

theorem sign_twice (n : ℕ) (a : A) : (-1 : ℤ)^n • ((-1 : ℤ)^n • a) = a := by
  rw [← mul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

theorem sign_zero {a : A} (n : ℕ) (h : (-1 : ℤ)^n • a = 0) : a = 0 := by
  rw [← sign_twice n a,h,smul_zero]

theorem alt_cancel {f g : ℕ → A} (hi : i ≤ n)
    (h : ∀ j, i ≤ j → j < n → f (j+1) = g j) :
    alt (n+1) f + alt n g = alt (i+1) f + alt i g := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [alt_succ (n+1),alt_succ n g,h n hn (by omega),pow_succ,mul_neg_one,neg_smul]
    have he := ih fun j hj hj' => h j hj (by omega)
    rw [← he]
    abel

theorem alt_degen {f g : ℕ → A} (hi : i < n)
    (hf : ∀ j, j < i → f j = 0) (hg : ∀ j, j < i → g j = 0)
    (he : f i = f (i+1)) (h : ∀ j, i < j → j < n → f (j+1) = g j) :
    alt (n+1) f + alt n g = (-1 : ℤ)^i • g i := by
  rw [alt_cancel (i := i+1) hi h,alt_succ (i+1),alt_last hf,alt_last hg,he,pow_succ,
    mul_neg_one,neg_smul,add_neg_cancel,zero_add]

/-- Pair the two ways of deleting two vertices. -/
theorem alt_twice (f : ℕ → ℕ → A) (h : ∀ i j, i ≤ j → f i (j+1) = f j i) (n : ℕ) :
    alt (n+1) (fun j => alt n (fun i => f i j)) = 0 := by
  induction n with
  | zero => simp [alt_succ]
  | succ n ih =>
    rw [alt_succ (n+1)]
    have he : alt (n+1) (fun i => f i (n+1)) = alt (n+1) (f n) :=
      alt_eq fun i hi => h i n (by omega)
    rw [he,show (fun j => alt (n+1) fun i => f i j) =
      fun j => alt n (fun i => f i j) + (-1 : ℤ)^n • f n j from
        funext fun _ => alt_succ _ _,alt_add,alt_zsmul,ih,zero_add,
      pow_succ,mul_neg_one,neg_smul,add_neg_cancel]

end Parafree.Pro.Homology.Kan

end

/-!
## The chain complex of the levelwise abelianization
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {G H : Type} [Group G] [Group H]

def abMap (f : G →* H) : Ab G →+ Ab H :=
  MonoidHom.toAdditive (Abelianization.map f)

@[simp] theorem abMap_apply (f : G →* H) (x : G) : abMap f (ab x) = ab (f x) :=
  congrArg Additive.ofMul (Abelianization.map_of f x)

theorem ab_eq {x y : G} (h : ab x = ab y) (f : G →* H) : ab (f x) = ab (f y) := by
  rw [← abMap_apply f x]
  exact (congrArg (abMap f) h).trans (abMap_apply f y)

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

abbrev face (i : ℕ) : Ab (X (n+1)) →+ Ab (X n) := abMap (d i)
abbrev degen (i : ℕ) : Ab (X n) →+ Ab (X (n+1)) := abMap (s i)

theorem face_face {i j : ℕ} (h : i ≤ j) (x : Ab (X (n+2))) :
    face i (face (j+1) x) = face j (face i x) := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  simp only [face,abMap_apply,dd h]

theorem face_degen {i : ℕ} (hi : i ≤ n) (x : Ab (X n)) : face i (degen i x) = x := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  simp only [face,degen,abMap_apply,ds hi]

theorem face_degen' {i : ℕ} (hi : i ≤ n) (x : Ab (X n)) :
    face (i+1) (degen i x) = x := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  simp only [face,degen,abMap_apply,ds' hi]

theorem face_degen_lt {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : Ab (X (n+1))) :
    face i (degen (j+1) x) = degen j (face i x) := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  simp only [face,degen,abMap_apply,ds_lt h hj]

theorem face_degen_gt {i j : ℕ} (h : i < j) (hi : i ≤ n) (x : Ab (X (n+1))) :
    face (j+1) (degen i x) = degen i (face j x) := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  simp only [face,degen,abMap_apply,ds_gt h hi]

def bd (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) :
    Ab (X (n+1)) →+ Ab (X n) :=
  AddMonoidHom.mk' (fun x => alt (n+2) fun i => face i x)
    (fun x y => by simp only [map_add,alt_add])

theorem bd_apply (x : Ab (X (n+1))) :
    bd X n x = alt (n+2) (fun i => face i x) := rfl

theorem bd_ab (x : X (n+1)) :
    bd X n (ab x) = alt (n+2) (fun i => ab (d i x)) := by
  simp only [bd_apply,face,abMap_apply]

theorem bd_bd (x : Ab (X (n+2))) : bd X n (bd X (n+1) x) = 0 := by
  rw [bd_apply (n := n+1),map_alt]
  exact alt_twice (fun i j => face i (face j x)) (fun _ _ h => face_face h x) (n+2)

theorem bd_N {x : X (n+1)} (h : x ∈ N X n) :
    bd X n (ab x) = ab (d 0 x) := by
  rw [bd_ab]
  exact alt_first fun i hi => by rw [mem_N.mp h i (by omega),ab_one]

theorem bd_cycle {x : X (n+1)} (h : x ∈ Z X (n+1)) : bd X n (ab x) = 0 := by
  rw [bd_ab]
  exact alt_vanish fun i hi => by rw [mem_Z.mp h i (by omega),ab_one]

theorem bd_degen {i : ℕ} (hi : i ≤ n) {x : Ab (X (n+1))}
    (hx : bd X n x = 0) (hz : ∀ j, j < i → face j x = 0) :
    bd X (n+1) (degen i x) = (-1 : ℤ)^i • degen i (face i x) := by
  have he : bd X (n+1) (degen i x) + degen i (bd X n x) =
      (-1 : ℤ)^i • degen i (face i x) := by
    rw [bd_apply,bd_apply,map_alt]
    apply alt_degen (by omega : i < n+2)
    · intro j hj
      cases i with
      | zero => omega
      | succ i =>
        rw [face_degen_lt (show j ≤ i by omega) (by omega),hz j hj,map_zero]
    · intro j hj
      rw [hz j hj,map_zero]
    · rw [face_degen (Nat.le_succ_of_le hi),face_degen' (Nat.le_succ_of_le hi)]
    · intro j hj _
      exact face_degen_gt hj hi x
  simpa only [hx,map_zero,add_zero] using he

def ExactAt (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) : Prop :=
  ∀ x : Ab (X (n+1)), bd X n x = 0 → ∃ y, bd X (n+1) y = x

theorem normalize_bd (x : Ab (X (n+1))) (hx : bd X n x = 0)
    (i : ℕ) (hi : i ≤ n+1) :
    ∃ z, bd X n z = 0 ∧ (∀ j, j < i → face j z = 0) ∧ ∃ y, z + bd X (n+1) y = x := by
  induction i with
  | zero => exact ⟨x,hx,fun j hj => by omega,0,by simp⟩
  | succ i ih =>
    obtain ⟨z,hz,hf,y,hy⟩ := ih (by omega)
    let w := (-1 : ℤ)^i • degen i z
    have hw : bd X (n+1) w = degen i (face i z) := by
      rw [show w = (-1 : ℤ)^i • degen i z from rfl,map_zsmul,
        bd_degen (by omega : i ≤ n) hz hf,sign_twice]
    refine ⟨z-bd X (n+1) w,by rw [map_sub,hz,bd_bd,sub_zero],?_,w+y,?_⟩
    · intro j hj
      rw [hw,map_sub]
      by_cases he : j = i
      · subst j
        rw [face_degen (by omega : i ≤ n),sub_self]
      cases i with
      | zero => omega
      | succ i =>
        cases n with
        | zero => omega
        | succ n => rw [hf j (by omega),face_degen_lt (by omega : j ≤ i) (by omega),
          face_face (by omega : j ≤ i),hf j (by omega),map_zero,map_zero,sub_zero]
    · rw [map_add,← add_assoc,sub_add_cancel,hy]

theorem exact_of_faces (h : ∀ x : Ab (X (n+1)), (∀ i, i ≤ n+1 → face i x = 0) →
    ∃ y, bd X (n+1) y = x) : ExactAt X n := by
  intro x hx
  obtain ⟨z,hz,hf,y,hy⟩ := normalize_bd x hx (n+1) le_rfl
  have hn : face (n+1) z = 0 := by
    rw [bd_apply,alt_last hf] at hz
    exact sign_zero _ hz
  obtain ⟨v,hv⟩ := h z fun i hi => (lt_or_eq_of_le hi).elim (hf i) (fun he => he.symm ▸ hn)
  exact ⟨v+y,by rw [map_add,hv,hy]⟩

end Parafree.Pro.Homology.Kan

end

/-!
## Coordinates for the bar differential in the loop construction
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finsupp

variable {G : Type} [Group G] {m n : ℕ}

def increment (v : ℕ → G) : ℕ → G
  | 0 => v 0
  | i+1 => (v i)⁻¹ * v (i+1)

def labels (n : ℕ) (v : ℕ → G) (i : Fin n) := increment v i.val

theorem labels_prev (v : ℕ → G) (i : ℕ) {j : ℕ} (hj : j < i) :
    increment (v ∘ skip i) j = increment v j := by
  cases j with
  | zero => simp [increment,skip,show 0 < i by omega]
  | succ j => simp [increment,skip,hj,show j < i by omega]

theorem labels_next (v : ℕ → G) (i : ℕ) {j : ℕ} (hj : i < j) :
    increment (v ∘ skip i) j = increment v (j+1) := by
  cases j with
  | zero => omega
  | succ j =>
    simp [increment,skip,show ¬ j < i by omega,show ¬ j+1 < i by omega]

theorem labels_mid (v : ℕ → G) (i : ℕ) :
    increment (v ∘ skip i) i = increment v i * increment v (i+1) := by
  cases i with
  | zero => simp [increment,skip]
  | succ i =>
    simp [increment,skip,mul_assoc]

theorem labels_contract (v : ℕ → G) (i : Fin (n+1)) :
    Fin.contractNth i (· * ·) (labels (n+1) v) = labels n (v ∘ skip i.val) := by
  funext j
  rcases lt_trichotomy j.val i.val with h|h|h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    exact (labels_prev v i.val h).symm
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    change increment v j.val * increment v (j.val+1) = increment _ j.val
    rw [h,labels_mid]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    exact (labels_next v i.val h).symm

theorem labels_tail (v : ℕ → G) :
    (fun i : Fin n => labels (n+1) v i.succ) = labels n (root v ∘ Nat.succ) := by
  funext i
  change increment v (i.val+1) = increment (root v ∘ Nat.succ) i.val
  cases i.val <;> simp [root,increment,mul_inv_rev,mul_assoc]

def walk (u : Fin n → G) : ℕ → G
  | 0 => if h : 0 < n then u ⟨0,h⟩ else 1
  | j+1 => walk u j * if h : j+1 < n then u ⟨j+1,h⟩ else 1

theorem labels_walk (u : Fin n → G) : labels n (walk u) = u := by
  funext i
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => simp [labels,increment,walk,hi]
  | succ i => simp [labels,increment,walk,hi]

theorem walk_labels (v : ℕ → G) (j : ℕ) (h : j < n) :
    walk (labels n v) j = v j := by
  induction j with
  | zero => simp [walk,labels,increment,h]
  | succ j ih =>
    rw [walk,dif_pos h,ih (by omega)]
    exact mul_inv_cancel_left _ _

abbrev C (G : Type) (n : ℕ) := (Fin n → G) →₀ ℤ
abbrev block (n : ℕ) (v : ℕ → G) : C G n := single (labels n v) 1

theorem blocks (x : C G n) (p : C G n → Prop) (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a+b))
    (hscale : ∀ r : ℤ, ∀ v, p (r • block n (G := G) v)) : p x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add a b ha hb => exact hadd a b ha hb
  | single u r =>
    simpa only [block,labels_walk,Finsupp.smul_single,smul_eq_mul,mul_one] using hscale r (walk u)

theorem block_eq {v w : ℕ → G} (h : ∀ i, i < n → v i = w i) : block n v = block n w := by
  have he : labels n v = labels n w := by
    funext j
    rcases j with ⟨i,hi⟩
    cases i with
    | zero => exact h 0 hi
    | succ i =>
      change (v i)⁻¹ * v (i+1) = (w i)⁻¹ * w (i+1)
      rw [h i (by omega),h _ hi]
  rw [block,block,he]

abbrev diff (G : Type) [Group G] (n : ℕ) : C G (n+1) →+ C G n :=
  (groupHomology.inhomogeneousChains.d (Surface.trivial ℤ G) n).hom.toAddMonoidHom

theorem diff_block (v : ℕ → G) :
    diff G n (block (n+1) v) = block n (root v ∘ Nat.succ) -
      alt (n+1) (fun j => block n (v ∘ skip j)) := by
  change groupHomology.inhomogeneousChains.d (Surface.trivial ℤ G) n
    (single (labels (n+1) v) 1) = _
  rw [groupHomology.inhomogeneousChains.d_single,labels_tail]
  change block n (root v ∘ Nat.succ) + (∑ j : Fin (n+1), (-1 : ℤ)^(j.val+1) •
    single (Fin.contractNth j (· * ·) (labels (n+1) v)) (1 : ℤ)) = _
  rw [sub_eq_add_neg,alt,← Fin.sum_univ_eq_sum_range,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ,mul_neg_one,neg_smul,labels_contract]

end Parafree.Pro.Homology.Kan

end

/-!
## A split pair between bar chains and abelianized loop words
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finsupp

variable {G α D : Type} [Group G] [AddCommGroup D] (μ : α → G) {n : ℕ}

def onGen (f : Generator μ n → D) : Ab (Loop μ n) →+ D :=
  abHomEquiv _ _ (FreeGroup.lift fun a => Multiplicative.ofAdd (f a))

theorem onGen_apply (f : Generator μ n → D) (a : Generator μ n) :
    onGen μ f (ab (FreeGroup.of a)) = f a := by
  rw [onGen,abHomEquiv_apply,FreeGroup.lift_apply_of]
  rfl

theorem on_paths {f g : Ab (Loop μ n) →+ D}
    (h : ∀ v, f (ab (path μ n v)) = g (ab (path μ n v)))
    (k : ∀ a i, i < n → f (ab (slit μ n a (i+1))) = g (ab (slit μ n a (i+1)))) :
    f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := ab_surjective x
  induction x using Kan.induction μ with
  | one => simp
  | mul x y hx hy => simp only [ab_mul,map_add,hx,hy]
  | inv x hx => simp only [ab_inv,map_neg,hx]
  | bar v => exact h v
  | disk a i hi => exact k a i hi

def into (n : ℕ) : C G (n+1) →+ Ab (Loop μ n) :=
  (linearCombination ℤ (fun u => ab (path μ n (walk u)))).toAddMonoidHom

theorem into_block (v : ℕ → G) :
    into μ n (block (n+1) v) = ab (path μ n v) := by
  change linearCombination ℤ (fun u => ab (path μ n (walk u))) (single (labels (n+1) v) 1) = _
  rw [linearCombination_single,one_smul]
  exact congrArg ab (path_eq μ (fun i hi => walk_labels v i (by omega)))

def corrected (n : ℕ) (v : ℕ → G) : C G (n+1) :=
  block (n+1) v - block (n+1) (root v)

theorem corrected_eq {v w : ℕ → G} (h : ∀ i, i ≤ n → v i = w i) :
    corrected n v = corrected n w := by
  rw [corrected,corrected,block_eq (w := w) (fun _ hi => h _ (by omega)),
    block_eq (v := root v) (w := root w) (by
      intro i hi
      rw [root,root,h 0 (Nat.zero_le _),h _ (by omega)])]

def out (n : ℕ) : Ab (Loop μ n) →+ C G (n+1) :=
  onGen μ fun
    | .bar v => corrected n v.val
    | .disk _ _ => 0

theorem out_path (v : ℕ → G) : out μ n (ab (path μ n v)) = corrected n v := by
  by_cases hv : v 0 = 1
  · have he : root v = v := funext fun _ => by simp [root,hv]
    rw [path_triv μ hv,ab_one,map_zero,corrected,he,sub_self]
  rw [path,dif_neg hv,out,onGen_apply]
  exact corrected_eq fun _ hi => clip_at _ hi

theorem out_slit (a : α) (i : ℕ) (hi : i < n) :
    out μ n (ab (slit μ n a (i+1))) = 0 := by
  rw [slit,disk,dif_neg (by simp [step]),dif_neg (by simp [step,show ¬ n < i+1 by omega]),
    dif_pos (step_valid _ _),out,onGen_apply]

theorem into_out (v : ℕ → G) :
    into μ n (out μ n (ab (path μ n v))) = ab (path μ n v) := by
  rw [out_path,corrected,map_sub,into_block,into_block,path_triv μ (root_zero _),ab_one,sub_zero]

theorem into_diff_block (v : ℕ → G) :
    into μ n (diff G (n+1) (block (n+2) v)) = -bd (Loop μ) n (ab (path μ (n+1) v)) := by
  rw [diff_block,map_sub,into_block,map_alt,bd_ab,alt_tail (n+1),alt_tail (n+1)]
  simp only [into_block,d_zero_path,ab_mul,ab_inv,d_pos_path,
    show skip 0 = Nat.succ from funext fun _ => if_neg (Nat.not_lt_zero _)]
  abel

theorem into_diff (u : C G (n+2)) :
    into μ n (diff G (n+1) u) = -bd (Loop μ) n (into μ (n+1) u) := by
  induction u using blocks
  · simp
  · rename_i a b ha hb
    simp only [map_add,ha,hb,neg_add]
  · rename_i r v
    simp only [map_zsmul,into_diff_block,into_block,smul_neg]

theorem out_face (v : ℕ → G) (j : ℕ) :
    out μ n (ab (d j (path μ (n+1) v))) =
      block (n+1) (v ∘ skip j) - block (n+1) (root v ∘ skip j) := by
  cases j with
  | zero =>
    rw [d_zero_path,ab_mul,ab_inv,map_add,map_neg,out_path,out_path,corrected,corrected,
      root_comp,show skip 0 = Nat.succ from funext fun _ => if_neg (Nat.not_lt_zero _)]
    abel
  | succ j =>
    have he : root (v ∘ skip (j+1)) = root v ∘ skip (j+1) := by
      funext i
      simp only [root,Function.comp_apply,show skip (j+1) 0 = 0 from if_pos (by omega)]
    rw [d_pos_path,out_path,corrected,he]

theorem diff_corrected (v : ℕ → G) :
    diff G (n+1) (corrected (n+1) v) =
      -(out μ n (bd (Loop μ) n (ab (path μ (n+1) v)))) := by
  rw [corrected,map_sub,diff_block,diff_block,show root (root v) = root v from
    funext fun _ => by simp [root],bd_ab,map_alt]
  simp only [out_face,alt_sub]
  abel

theorem diff_out (x : Ab (Loop μ (n+1))) (h : into μ (n+1) (out μ (n+1) x) = x) :
    diff G (n+1) (out μ (n+1) x) = -(out μ n (bd (Loop μ) n x)) := by
  suffices hh : ∀ y : C G (n+2),
      diff G (n+1) (out μ (n+1) (into μ (n+1) y)) =
        -(out μ n (bd (Loop μ) n (into μ (n+1) y))) by
    simpa only [h] using hh (out μ (n+1) x)
  intro y
  induction y using blocks
  · simp
  · rename_i a b ha hb
    simp only [map_add,ha,hb,neg_add]
  · rename_i r v
    simp only [map_zsmul,into_block,out_path,diff_corrected μ,smul_neg]

end Parafree.Pro.Homology.Kan

end

/-!
## The disk contribution and exactness of abelianized loop words
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open CategoryTheory CategoryTheory.Limits

variable {G α D : Type} [Group G] [AddCommGroup D] (μ : α → G) {n : ℕ}

def indexCut (t : Cut n) : Fin n := (cut_step t).choose

theorem indexCut_eq {i : ℕ} (hi : i < n) {t : Cut n}
    (ht : ∀ j, j ≤ n → t.val j = step (i+1) j) : (indexCut t).val = i := by
  let k := indexCut t
  have he : t.val = step (k.val+1) := (cut_step t).choose_spec
  have h₁ := ht i hi.le
  have h₂ := ht k.val k.isLt.le
  rw [he] at h₁ h₂
  unfold step at h₁ h₂
  change k.val = i
  split_ifs at h₁ h₂ <;> omega

def select (n : ℕ) (f : α → ℕ → D) : Ab (Loop μ n) →+ D :=
  onGen μ fun
    | .bar _ => 0
    | .disk a t => f a (indexCut t).val

theorem select_path (f : α → ℕ → D) (v : ℕ → G) :
    select μ n f (ab (path μ n v)) = 0 := by
  by_cases hv : v 0 = 1
  · rw [path_triv μ hv,ab_one,map_zero]
  rw [path,dif_neg hv,select,onGen_apply]

theorem select_slit (f : α → ℕ → D) (a : α) (i : ℕ) (hi : i < n) :
    select μ n f (ab (slit μ n a (i+1))) = f a i := by
  rw [slit,disk,dif_neg (by simp [step]),dif_neg (by simp [step,show ¬ n < i+1 by omega]),
    dif_pos (step_valid _ _),select,onGen_apply]
  exact congrArg (f a) (indexCut_eq hi (fun _ hj => clip_at (step (i+1)) hj))

def shift (μ : α → G) (n : ℕ) : Ab (Loop μ n) →+ Ab (Loop μ (n+1)) :=
  select μ n fun a k => ab (slit μ (n+1) a (k+2))
def firstCut (μ : α → G) (n : ℕ) : Ab (Loop μ n) →+ Ab (Loop μ (n+1)) :=
  select μ n fun a k => if k = 0 then ab (slit μ (n+1) a 1) else 0

/-- On a meridian disk the first face recovers all cuts except the first,
which is recovered by the last face. -/
theorem disc_split (hn : 1 ≤ n) (x : Ab (Loop μ (n+1))) :
    into μ (n+1) (out μ (n+1) x) + shift μ n (face 0 x) +
      firstCut μ n (face (n+1) x) = x := by
  let f := (into μ (n+1)).comp (out μ (n+1)) + (shift μ n).comp (face 0) +
    (firstCut μ n).comp (face (n+1))
  have he : f = AddMonoidHom.id _ := by
    apply on_paths
    · intro v
      simp only [f,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.id_apply,
        into_out,face,abMap_apply,d_zero_path,d_pos_path,ab_mul,ab_inv,map_add,map_neg,
        shift,firstCut,select_path,neg_zero,add_zero]
    · intro a i hi
      simp only [f,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.id_apply,
        out_slit μ a i hi,map_zero,zero_add,face,abMap_apply,d_slit,
        if_pos (Nat.zero_le i),if_neg (show ¬ n+1 ≤ i by omega),shift,firstCut]
      cases i with
      | zero =>
        rw [slit_zero,point,select_path,zero_add,select_slit μ _ _ 0 hn,if_pos rfl]
      | succ i =>
        rw [select_slit μ _ _ i (by omega)]
        by_cases hit : i+1 < n
        · rw [select_slit μ _ _ (i+1) hit,if_neg (by omega),add_zero]
        rw [slit_large μ a (by omega : n < i+1+1),ab_one,map_zero,add_zero]
  exact DFunLike.congr_fun he x

theorem disk_free (hn : 1 ≤ n) (x : Ab (Loop μ (n+1)))
    (hf : ∀ i, i ≤ n+1 → face i x = 0) : into μ (n+1) (out μ (n+1) x) = x := by
  simpa only [hf 0 (Nat.zero_le _),hf _ le_rfl,map_zero,add_zero] using disc_split μ hn x

theorem exact_at (hn : 1 ≤ n)
    (h : IsZero (groupHomology (Surface.trivial ℤ G) (n+2))) : ExactAt (Loop μ) n := by
  apply exact_of_faces
  intro x hx
  have h0 := disk_free μ hn x hx
  have hz : bd (Loop μ) n x = 0 :=
    alt_vanish fun i hi => hx i (by omega)
  have hc : diff G (n+1) (out μ (n+1) x) = 0 := by
    rw [diff_out μ x h0,hz,map_zero,neg_zero]
  have hv := (vanishing_iff (Surface.trivial ℤ G) (n+1)).mp h
  simp only [ChainComplex.of_d] at hv
  obtain ⟨y,hy⟩ := hv _ hc
  change (groupHomology.inhomogeneousChains (Surface.trivial ℤ G)).d
    (n+2+1) (n+2) y = out μ (n+1) x at hy
  rw [groupHomology.inhomogeneousChains.d_def] at hy
  change diff G (n+2) y = out μ (n+1) x at hy
  refine ⟨-(into μ (n+2) y),?_⟩
  rw [map_neg,← into_diff,hy,h0]

theorem orr_exact (α : Type) (n : ℕ) (hn : 1 ≤ n) :
    ExactAt (Loop (unit (FreeGroup α) ∘ FreeGroup.of)) n :=
  exact_at _ hn (vanishes (e := MonoidHom.id _) Function.injective_id
    (Surface.trivial ℤ _) (n+2) (by omega))

end Parafree.Pro.Homology.Kan

end

/-!
## Reading meridian coefficients from the endpoints of an edge
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {G α D : Type} [Group G] [AddCommGroup D] (μ : α → G)

def paint (f : G →* Multiplicative D) : Ab (Loop μ 0) →+ D :=
  onGen μ fun
    | .bar v => (f (v.val 0)).toAdd
    | .disk _ _ => 0

theorem paint_path (f : G →* Multiplicative D) (v : ℕ → G) :
    paint μ f (ab (path μ 0 v)) = (f (v 0)).toAdd := by
  by_cases hv : v 0 = 1
  · rw [path_triv μ hv,ab_one,map_zero,hv,map_one]
    rfl
  rw [path,dif_neg hv,paint,onGen_apply]
  exact congrArg (fun x => (f x).toAdd) (clip_zero 0 v)

theorem paint_boundary (f : G →* Multiplicative D) (v : ℕ → G) :
    paint μ f (face 0 (ab (path μ 1 v))) = paint μ f (face 1 (ab (path μ 1 v))) := by
  simp only [face,abMap_apply,d_zero_path,d_pos_path  μ 0,ab_mul,ab_inv,map_add,map_neg,
    paint_path,Function.comp_apply,root,map_mul,map_inv]
  change (f (v 1)).toAdd + -(-(f (v 0)).toAdd + (f (v 1)).toAdd) = (f (v 0)).toAdd
  abel

def DiskExtension : Prop :=
  ∃ f : G →* Multiplicative (Ab (Loop μ 1)), ∀ a, (f (μ a)).toAdd = ab (slit μ 1 a 1)

theorem extend_disks {j : FreeGroup α →* G} (e : G →* P α)
    (he : ∀ a, e (j a) = unit (FreeGroup α) a) : DiskExtension (j ∘ FreeGroup.of) := by
  let f := FreeGroup.lift fun a =>
    Multiplicative.ofAdd (ab (slit (j ∘ FreeGroup.of) 1 a 1))
  obtain ⟨l,_,hl⟩ := extend_nil f
  refine ⟨l.comp e,fun a => ?_⟩
  rw [MonoidHom.comp_apply,Function.comp_apply,he,hl]
  simp [f]

theorem split_one (h : DiskExtension μ) (x : Ab (Loop μ 1))
    (h₀ : face 0 x = 0) (h₁ : face 1 x = 0) : into μ 1 (out μ 1 x) = x := by
  obtain ⟨f,hf⟩ := h
  have he : (into μ 1).comp (out μ 1) + (paint μ f).comp (face 0) -
      (paint μ f).comp (face 1) = AddMonoidHom.id _ := by
    apply on_paths
    · intro v
      simp only [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
        AddMonoidHom.id_apply,into_out,paint_boundary,add_sub_cancel_right]
    · intro a i hi
      have he : i = 0 := by omega
      subst i
      simp only [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
        AddMonoidHom.id_apply,out_slit μ a 0 (by decide : 0 < 1),map_zero,face,abMap_apply,
        d_slit,if_pos le_rfl,if_neg (by decide : ¬ 1 ≤ 0),slit_zero,
        slit_large μ a (by decide : 0 < 1),point,paint_path,hf,ab_one,zero_add,sub_zero]
  simpa only [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply,h₀,h₁,map_zero,add_zero,sub_zero] using DFunLike.congr_fun he x

end Parafree.Pro.Homology.Kan

end

/-!
## Removing the degenerate terms in bar degree two
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Finsupp

variable {G α : Type} [Group G] {n : ℕ}

abbrev Mod3 (G : Type) [Group G] := C G 2 ⧸ (diff G 2).range

abbrev strip : C G 2 →+ Mod3 G := QuotientAddGroup.mk' _

theorem strip_iff (z : C G 2) : strip z = 0 ↔ ∃ w, diff G 2 w = z :=
  QuotientAddGroup.eq_zero_iff _

theorem strip_diff (x : C G 3) : strip (diff G 2 x) = 0 :=
  (strip_iff _).mpr ⟨x,rfl⟩

abbrev cell (x y : G) : C G 2 := block 2 (fun i => if i = 0 then x else y)

theorem block_two (v : ℕ → G) : block 2 v = cell (v 0) (v 1) := by
  apply block_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem triple (v : ℕ → G) :
    diff G 2 (block 3 v) = cell ((v 0)⁻¹*v 1) ((v 0)⁻¹*v 2) -
      (cell (v 1) (v 2) - (cell (v 0) (v 2) - cell (v 0) (v 1))) := by
  rw [diff_block,alt_tail 2,alt_tail 1,alt_tail 0,alt_zero,sub_zero]
  rw [block_two,block_two,block_two,block_two]
  rfl

theorem first_unit (g : G) : strip (cell 1 g) = strip (cell (1 : G) 1) := by
  let v : ℕ → G := fun i => if i < 2 then 1 else g
  have he := strip_diff (block 3 v)
  rw [triple] at he
  simp only [show v 0 = 1 from rfl,show v 1 = 1 from rfl,show v 2 = g from rfl,inv_one,
    one_mul,sub_sub_cancel,map_sub,sub_eq_zero] at he
  exact he

theorem last_unit (g : G) : strip (cell g g) = strip (cell (1 : G) 1) := by
  have he := strip_diff (block 3 fun _ => g)
  rw [triple,inv_mul_cancel,sub_self,sub_zero,map_sub,sub_eq_zero] at he
  exact he.symm

def mass (n : ℕ) : C G n →+ ℤ :=
  (linearCombination ℤ (fun _ => (1 : ℤ))).toAddMonoidHom

theorem mass_block (v : ℕ → G) : mass n (block n v) = 1 := by
  change linearCombination ℤ (fun _ => (1 : ℤ)) (single (labels n v) 1) = 1
  rw [linearCombination_single,one_smul]

theorem mass_diff (x : C G 2) : mass 1 (diff G 1 x) = mass 2 x := by
  induction x using blocks
  · simp
  · rename_i a b ha hb
    simp only [map_add,ha,hb]
  · rename_i r v
    rw [map_zsmul,map_zsmul,map_zsmul,diff_block,alt_tail 1,alt_tail 0,alt_zero]
    simp only [map_sub,mass_block,sub_zero,sub_self]

variable (μ : α → G)

theorem strip_into (x : C G 2) : strip (out μ 1 (into μ 1 x)) =
    strip x - mass 2 x • strip (cell (1 : G) 1) := by
  induction x using blocks
  · simp
  · rename_i a b ha hb
    simp only [map_add,ha,hb,add_zsmul]
    abel
  · rename_i r v
    simp only [map_zsmul,into_block,out_path,corrected,map_sub,mass_block,smul_eq_mul,
      mul_one,block_two (root v),root_zero,first_unit,smul_sub]

theorem strip_cycle {x : C G 2} (hx : diff G 1 x = 0) :
    strip (out μ 1 (into μ 1 x)) = strip x := by
  rw [strip_into,← mass_diff,hx,map_zero,zero_zsmul,sub_zero]

theorem strip_point (g : G) : strip (out μ 1 (ab (point μ 1 g))) = 0 := by
  rw [point,out_path,corrected,map_sub,block_two,block_two,root_zero,first_unit,last_unit,sub_self]

theorem strip_boundary (x : Ab (Loop μ 2)) : strip (out μ 1 (bd (Loop μ) 1 x)) = 0 := by
  have he : strip.comp ((out μ 1).comp (bd (Loop μ) 1)) = 0 := by
    apply on_paths
    · intro v
      change strip (out μ 1 (bd (Loop μ) 1 (ab (path μ 2 v)))) = 0
      have hh := strip_diff (corrected 2 v)
      rw [diff_corrected μ,map_neg,neg_eq_zero] at hh
      exact hh
    · intro a i hi
      change strip (out μ 1 (bd (Loop μ) 1 (ab (slit μ 2 a (i+1))))) = 0
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
        simp [bd_ab,alt_tail,d_slit,slit_zero,slit_large μ a (by decide : 1 < 2)]
      exact (strip_iff _).mp (strip_point μ _)
  exact DFunLike.congr_fun he x

end Parafree.Pro.Homology.Kan

end

/-!
## Comparing bar cycles with the degree two maps of mathlib
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open CategoryTheory groupHomology
open Coeff

variable {G : Type} [Group G]

abbrev T (G : Type) [Group G] := Surface.trivial ℤ G

def rep : cycles₂ (T G) →+ C G 2 :=
  (chainsIso₂ (T G)).inv.hom.toAddMonoidHom.comp
    (cycles₂ (T G)).subtype.toAddMonoidHom

theorem rep_diff (x : cycles₂ (T G)) : diff G 1 (rep x) = 0 := by
  change inhomogeneousChains.d (T G) 1 ((chainsIso₂ (T G)).inv x.val) = 0
  rw [← inhomogeneousChains.d_def,← ModuleCat.comp_apply,eq_d₂₁_comp_inv,
    ModuleCat.comp_apply,show d₂₁ (T G) x.val = 0 from x.property,map_zero]

theorem rep_onto (x : C G 2) (hx : diff G 1 x = 0) : ∃ y : cycles₂ (T G), rep y = x := by
  have he : (inhomogeneousChains (T G)).d 2 1 x = 0 := by
    rw [inhomogeneousChains.d_def]
    exact hx
  have hz : (chainsIso₂ (T G)).hom x ∈ cycles₂ (T G) := by
    change d₂₁ (T G) ((chainsIso₂ (T G)).hom x) = 0
    rw [← ModuleCat.comp_apply,comp_d₂₁_eq,ModuleCat.comp_apply,he,map_zero]
  refine ⟨⟨_,hz⟩,?_⟩
  change (chainsIso₂ (T G)).inv ((chainsIso₂ (T G)).hom x) = x
  rw [← ModuleCat.comp_apply,CategoryTheory.Iso.hom_inv_id,ModuleCat.id_apply]

theorem rep_zero (x : cycles₂ (T G)) :
    pi₂ (T G) x = 0 ↔ strip (rep x) = 0 := by
  rw [pi₂_kernel,strip_iff]
  constructor
  · rintro ⟨w,hw⟩
    change d₃₂ (T G) w = x.val at hw
    refine ⟨(chainsIso₃ (T G)).inv w,?_⟩
    change inhomogeneousChains.d (T G) 2 ((chainsIso₃ (T G)).inv w) =
      (chainsIso₂ (T G)).inv x.val
    rw [← inhomogeneousChains.d_def,← ModuleCat.comp_apply,eq_d₃₂_comp_inv,ModuleCat.comp_apply,hw]
  · rintro ⟨w,hw⟩
    change inhomogeneousChains.d (T G) 2 w = (chainsIso₂ (T G)).inv x.val at hw
    rw [← inhomogeneousChains.d_def] at hw
    refine ⟨(chainsIso₃ (T G)).hom w,?_⟩
    change d₃₂ (T G) ((chainsIso₃ (T G)).hom w) = x.val
    rw [← ModuleCat.comp_apply,comp_d₃₂_eq,ModuleCat.comp_apply,hw,← ModuleCat.comp_apply,
      CategoryTheory.Iso.inv_hom_id,ModuleCat.id_apply]

end Parafree.Pro.Homology.Kan

end

/-!
## The second homotopy group from bar cycles, including natural edge representatives
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Paths

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable (p : Paths X)

def toClass : Ab (X 1) →+ GroupAt X 0 :=
  MonoidHom.toAdditive (Abelianization.lift p.transport)

theorem toClass_ab (x : X 1) :
    p.toClass (ab x) = Additive.ofMul (p.transport x) :=
  congrArg Additive.ofMul (Abelianization.lift_apply_of p.transport x)

theorem toClass_bd (x : Ab (X 2)) : p.toClass (bd X 1 x) = 0 := by
  obtain ⟨x,rfl⟩ := ab_surjective x
  simp only [bd_ab,alt_tail,alt_zero,map_sub,sub_zero,toClass_ab,p.transport_boundary]
  change Additive.ofMul (p.transport (d 0 x)) -
    (Additive.ofMul (p.transport (d 0 x)) + Additive.ofMul (p.transport (d 2 x)) -
      Additive.ofMul (p.transport (d 2 x))) = 0
  abel

theorem ends_ab {x : X 1} (h : bd X 0 (ab x) = 0) :
    ab (p.ends x) = ab (s 0 (d 1 x)) := by
  have he : ab (d 0 x) = ab (d 1 x) := by
    simpa only [bd_ab,alt_tail,alt_zero,sub_zero,sub_eq_zero] using h
  rw [ends,back,ab_mul,ab_mul,ab_inv,ab_eq he p.up]
  abel

theorem toClass_kernel {z : Ab (X 1)} (hz : bd X 0 z = 0)
    (ht : p.toClass z = 0) : ∃ w, bd X 1 w = z := by
  obtain ⟨x,rfl⟩ := ab_surjective z
  rw [toClass_ab] at ht
  have h : (p.closing x).val ∈ B X 1 := (cls_one (x := p.closing x)).mp
    (congrArg Additive.toMul ht)
  obtain ⟨y,hy,rfl'⟩ := mem_B.mp h
  let a := s 0 (d 1 x)
  have he : bd X 1 (ab (s 0 a)) = ab a := by
    rw [bd_ab,alt_tail 2,alt_tail 1,alt_tail 0,alt_zero,sub_zero,ds_zero,ds_one,
      ds_gt (show 0 < 1 by decide) le_rfl]
    simp [a]
  refine ⟨ab y + ab (s 0 a),?_⟩
  rw [map_add,he,bd_N (mem_N.mpr hy),rfl']
  change ab (x * (p.ends x)⁻¹) + ab (s 0 (d 1 x)) = ab x
  rw [ab_mul,ab_inv,p.ends_ab hz]
  abel

end Paths

open groupHomology
variable {G α : Type} [Group G] {μ : α → G} (p : Paths (Loop μ))

def fromBar : C G 2 →+ GroupAt (Loop μ) 0 :=
  p.toClass.comp (into μ 1)

theorem fromBar_diff (x : C G 3) : fromBar p (diff G 2 x) = 0 := by
  rw [fromBar,AddMonoidHom.comp_apply,into_diff,map_neg,p.toClass_bd,neg_zero]

theorem fromBar_iff {x : C G 2} (hx : diff G 1 x = 0) :
    fromBar p x = 0 ↔ strip x = 0 := by
  constructor
  · intro h
    have hz : bd (Loop μ) 0 (into μ 1 x) = 0 := by
      have hh := into_diff μ (n := 0) x
      rw [hx,map_zero,eq_neg_iff_add_eq_zero,zero_add] at hh
      exact hh
    obtain ⟨y,hy⟩ := p.toClass_kernel hz h
    rw [← strip_cycle μ hx,← hy,strip_boundary]
  · intro h
    obtain ⟨w,rfl⟩ := (strip_iff x).mp h
    exact fromBar_diff p w

include p in
theorem comparison_lift (h : DiskExtension μ) :
    ∃ e : Surface.second ℤ G ≃+ GroupAt (Loop μ) 0,
      ∀ z : cycles₂ (T G), e (Coeff.pi₂ _ z) = fromBar p (rep z) := by
  let a := Coeff.pi₂ (T G)
  let b := (fromBar p).comp (rep (G := G))
  have ha := Coeff.pi₂_surj (T G)
  have he (x : cycles₂ (T G)) : a x = 0 ↔ b x = 0 :=
    (rep_zero x).trans (fromBar_iff p (rep_diff x)).symm
  let t := Coeff.descend a ha b (fun x => (he x).mp)
  have ht (x : cycles₂ (T G)) : t (a x) = b x := Coeff.descend_apply _ _ _ _ _
  refine ⟨AddEquiv.ofBijective t ⟨?_,?_⟩,ht⟩
  · intro x y heq
    obtain ⟨w,hw⟩ := ha (x-y)
    have hz : b w = 0 := by rw [← ht,hw,map_sub,heq,sub_self]
    exact sub_eq_zero.mp (hw.symm.trans ((he w).mpr hz))
  · intro x
    obtain ⟨z,hz⟩ := cls_surj x.toMul
    have h₀ : face 0 (ab z.val) = 0 := by
      rw [face,abMap_apply,mem_Z.mp z.property 0 (by decide),ab_one]
    have h₁ : face 1 (ab z.val) = 0 := by
      rw [face,abMap_apply,mem_Z.mp z.property 1 le_rfl,ab_one]
    have hu := split_one μ h (ab z.val) h₀ h₁
    have hv : diff G 1 (out μ 1 (ab z.val)) = 0 := by
      rw [diff_out μ _ hu,bd_cycle z.property,map_zero,neg_zero]
    obtain ⟨w,hw⟩ := rep_onto _ hv
    refine ⟨a w,?_⟩
    rw [ht]
    change p.toClass (into μ 1 (rep w)) = x
    rw [hw,hu,p.toClass_ab,p.transport_cycle,hz]
    rfl

include p in
theorem pi_comparison (h : DiskExtension μ) :
    Nonempty (Surface.second ℤ G ≃+ GroupAt (Loop μ) 0) :=
  ⟨(comparison_lift p h).choose⟩

theorem orr_pi_two (α : Type) [Finite α] :
    Nonempty (Surface.second ℤ (P α) ≃+ GroupAt (space α) 0) := by
  obtain ⟨p⟩ := paths_of_connected (orr_connected α)
  exact pi_comparison p (extend_disks (j := unit (FreeGroup α)) (MonoidHom.id _) fun _ => rfl)

end Parafree.Pro.Homology.Kan

end
