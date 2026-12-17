module

public import Parafree.Characters
public import Mathlib.Tactic.Abel
public import Parafree.HmlGeneration
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Simplicial groups in finite ordinal coordinates
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

/-- A map from [m] to [n]. Values after m are ignored by every operator. -/
def Valid (m n : ℕ) (f : ℕ → ℕ) : Prop := Monotone f ∧ f m ≤ n

theorem Valid.le {m n : ℕ} {f : ℕ → ℕ} (h : Valid m n f)
    {i : ℕ} (hi : i ≤ m) : f i ≤ n := (h.1 hi).trans h.2

theorem Valid.comp {k m n : ℕ} {f g : ℕ → ℕ} (hf : Valid m n f)
    (hg : Valid k m g) : Valid k n (f ∘ g) := ⟨hf.1.comp hg.1,hf.le hg.2⟩

def skip (i j : ℕ) : ℕ := if j < i then j else j + 1
def dup (i j : ℕ) : ℕ := if j ≤ i then j else j - 1

theorem skip_valid (n i : ℕ) : Valid n (n+1) (skip i) := by
  constructor
  · intro j k hj
    unfold skip
    split_ifs <;> omega
  · unfold skip
    split <;> omega

theorem dup_valid {n i : ℕ} (h : i ≤ n) : Valid (n+1) n (dup i) := by
  constructor
  · intro j k hj
    unfold dup
    split_ifs <;> omega
  · unfold dup
    split <;> omega

/-- A contravariant action of the finite nonempty ordinals.
Only values at valid ordinal maps are used. -/
class Simplicial (X : ℕ → Type) [∀ n, Group (X n)] where
  pull (m n : ℕ) (f : ℕ → ℕ) : X n →* X m
  congr {m n : ℕ} (f g : ℕ → ℕ) : (∀ i, i ≤ m → f i = g i) →
    pull m n f = pull m n g
  ident (n : ℕ) : pull n n id = MonoidHom.id _
  trans {k m n : ℕ} {f g : ℕ → ℕ} : Valid m n f → Valid k m g →
    (pull k m g).comp (pull m n f) = pull k n (f ∘ g)

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

abbrev res (m : ℕ) (f : ℕ → ℕ) : X n →* X m := Simplicial.pull m n f
abbrev d (i : ℕ) : X (n+1) →* X n := res n (skip i)
abbrev s (i : ℕ) : X n →* X (n+1) := res (n+1) (dup i)

theorem res_eq {m : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i ≤ m → f i = g i) (x : X n) :
    res m f x = res m g x :=
  DFunLike.congr_fun (Simplicial.congr (X := X) (m := m) (n := n) f g h) x

theorem res_id {f : ℕ → ℕ} (h : ∀ i, i ≤ n → f i = i) (x : X n) : res n f x = x :=
  (res_eq (g := id) h x).trans (DFunLike.congr_fun (Simplicial.ident (X := X) n) x)

theorem res_comp {k m : ℕ} {f g : ℕ → ℕ} (hf : Valid m n f) (hg : Valid k m g)
    (x : X n) : res k g (res m f x) = res k (f ∘ g) x :=
  DFunLike.congr_fun (Simplicial.trans (X := X) hf hg) x

theorem dd {i j : ℕ} (h : i ≤ j) (x : X (n+2)) :
    d i (d (j+1) x) = d j (d i x) := by
  unfold d
  rw [res_comp (skip_valid _ _) (skip_valid _ _),
    res_comp (skip_valid _ _) (skip_valid _ _)]
  apply res_eq
  intro k hk
  simp only [Function.comp_apply,skip]
  split_ifs <;> omega

theorem ds_lt {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : X (n+1)) :
    d i (s (j+1) x) = s j (d i x) := by
  unfold d s
  rw [res_comp (dup_valid (Nat.succ_le_succ hj)) (skip_valid _ _),
    res_comp (skip_valid _ _) (dup_valid hj)]
  apply res_eq
  intro k hk
  simp only [Function.comp_apply,dup,skip]
  split_ifs <;> omega

theorem ds {i : ℕ} (hi : i ≤ n) (x : X n) : d i (s i x) = x := by
  rw [d,s,res_comp (dup_valid hi) (skip_valid _ _)]
  apply res_id
  intro k hk
  simp only [Function.comp_apply,dup,skip]
  split_ifs <;> omega

theorem ds' {i : ℕ} (hi : i ≤ n) (x : X n) : d (i+1) (s i x) = x := by
  rw [d,s,res_comp (dup_valid hi) (skip_valid _ _)]
  apply res_id
  intro k hk
  simp only [Function.comp_apply,dup,skip]
  split_ifs <;> omega

theorem ds_gt {i j : ℕ} (h : i < j) (hi : i ≤ n) (x : X (n+1)) :
    d (j+1) (s i x) = s i (d j x) := by
  unfold d s
  rw [res_comp (dup_valid (Nat.le_succ_of_le hi)) (skip_valid _ _),
    res_comp (skip_valid _ _) (dup_valid hi)]
  apply res_eq
  intro k hk
  simp only [Function.comp_apply,dup,skip]
  split_ifs <;> omega

@[simp] theorem ds_zero (x : X n) : d 0 (s 0 x) = x := ds (Nat.zero_le _) x
@[simp] theorem ds_one (x : X n) : d 1 (s 0 x) = x := ds' (Nat.zero_le _) x

theorem ss {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : X n) :
    s i (s j x) = s (j+1) (s i x) := by
  have hi := h.trans hj
  unfold s
  rw [res_comp (dup_valid hj) (dup_valid (Nat.le_succ_of_le hi)),
    res_comp (dup_valid hi) (dup_valid (Nat.succ_le_succ hj))]
  apply res_eq
  intro k hk
  simp only [Function.comp_apply,dup]
  split_ifs <;> omega

end Parafree.Pro.Homology.Kan

end

/-!
## Moore cycles and boundaries of a simplicial group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

variable (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X]

/-- The positive-face Moore subgroup, with degree written as n+1. -/
def N (n : ℕ) : Subgroup (X (n+1)) :=
  ⨅ i : Fin (n+1), (d (X := X) (n := n) (i.val+1)).ker

/-- All faces of a sphere are the identity. -/
def Z : (n : ℕ) → Subgroup (X n)
  | 0 => ⊤
  | n+1 => ⨅ i : Fin (n+2), (d (X := X) (n := n) i.val).ker

def B (n : ℕ) : Subgroup (X n) := (N X n).map (d 0)

variable {X} {n : ℕ}

theorem mem_N {x : X (n+1)} : x ∈ N X n ↔ ∀ i, i ≤ n → d (i+1) x = 1 := by
  rw [N,Subgroup.mem_iInf]
  exact ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,fun h i => h i.val (by omega)⟩

theorem mem_Z {x : X (n+1)} : x ∈ Z X (n+1) ↔ ∀ i, i ≤ n+1 → d i x = 1 := by
  rw [Z,Subgroup.mem_iInf]
  exact ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,fun h i => h i.val (by omega)⟩

theorem mem_B {x : X n} : x ∈ B X n ↔
    ∃ y : X (n+1), (∀ i, i ≤ n → d (i+1) y = 1) ∧ d 0 y = x := by
  simp only [B,Subgroup.mem_map,mem_N]

theorem B_le (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) :
    B X n ≤ Z X n := by
  cases n with
  | zero => exact le_top
  | succ k =>
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_B.mp hx
    exact mem_Z.mpr fun i hi => by
      rw [← dd (Nat.zero_le i),hy i hi,map_one]

instance normal_B (n : ℕ) : (B X n).Normal := by
  constructor
  intro x hx g
  obtain ⟨y,hy,rfl⟩ := mem_B.mp hx
  refine mem_B.mpr ⟨s 0 g * y * (s 0 g)⁻¹,fun i hi => ?_,?_⟩
  · rw [map_mul,map_mul,hy i hi,map_inv,mul_one,mul_inv_cancel]
  · rw [map_mul,map_mul,map_inv,ds_zero]

/-- Classes modulo Moore boundaries, allowing arbitrary simplices for calculation. -/
abbrev ModB (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) := X n ⧸ B X n

abbrev q : X n →* ModB X n := QuotientGroup.mk' _

theorem q_one {x : X n} : q x = 1 ↔ x ∈ B X n := QuotientGroup.eq_one_iff _

/-- In dimension n this is πₙ of the simplicial group. For a loop group
the corresponding space degree is n+1. -/
def PiSub (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) :
    Subgroup (ModB X n) := (Z X n).map q

abbrev Pi (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) := ↥(PiSub X n)

def cls : Z X n →* Pi X n where
  toFun x := ⟨q x.val,⟨x.val,x.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one q)
  map_mul' x y := Subtype.ext (map_mul q x.val y.val)

theorem cls_val (x : Z X n) : (cls x).val = q x.val := rfl

theorem cls_surj : Function.Surjective (cls (X := X) (n := n)) := by
  intro x
  obtain ⟨a,ha,he⟩ := x.property
  exact ⟨⟨a,ha⟩,Subtype.ext he⟩

theorem cls_one {x : Z X n} : cls x = 1 ↔ x.val ∈ B X n :=
  ⟨fun h => q_one.mp (congrArg Subtype.val h),fun h => Subtype.ext (q_one.mpr h)⟩

theorem q_eq {x y : X n} (w : X (n+1)) (h : d 0 w = x) (h' : d 1 w = y)
    (ht : ∀ i, 1 ≤ i → i ≤ n → d (i+1) w = 1) (hy : y ∈ Z X n) :
    q x = q y := by
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul,q_one]
  refine mem_B.mpr ⟨w * (s 0 y)⁻¹,fun i hi => ?_,by rw [map_mul,map_inv,h,ds_zero]⟩
  cases i with
  | zero => rw [map_mul,map_inv,h',ds_one,mul_inv_cancel]
  | succ i =>
    cases n with
    | zero => omega
    | succ n =>
      rw [map_mul,map_inv,ht _ (by omega) hi,ds_gt (by omega) (by omega),
        mem_Z.mp hy _ hi,map_one,inv_one,one_mul]

/-- A sphere commutes modulo boundaries with any simplex whose first
face is trivial. The witness is a commutator of two degeneracies. -/
theorem comm_at_zero {x y : X (n+1)} (hx : x ∈ Z X (n+1)) (hy : d 0 y = 1) :
    q ⁅x,y⁆ = 1 := by
  have h := mem_Z.mp hx
  have hv : q (1 : X (n+1)) = q ⁅x,y⁆ := by
    refine q_eq (s 0 x * s 1 y * (s 0 x)⁻¹ * (s 1 y)⁻¹) ?_ ?_ ?_ ?_
    · simp [ds_lt (i := 0) (j := 0) le_rfl (Nat.zero_le n),hy]
    · simp [ds (show 1 ≤ n+1 by omega),commutatorElement_def]
    · intro i hi hin
      simp only [map_mul,map_inv,ds_gt (show 0 < i by omega) (Nat.zero_le n),h i hin,
        map_one,inv_one,one_mul,mul_one,mul_inv_cancel]
    · apply mem_Z.mpr
      intro i hi
      simp [commutatorElement_def,h i hi]
  exact hv.symm.trans (map_one _)

instance piComm (n : ℕ) : CommGroup (Pi X (n+1)) where
  __ := (PiSub X (n+1)).toGroup
  mul_comm x y := by
    obtain ⟨a,rfl⟩ := cls_surj x
    obtain ⟨b,rfl⟩ := cls_surj y
    apply Subtype.ext
    have hc := comm_at_zero a.property (mem_Z.mp b.property 0 (Nat.zero_le _))
    exact commutatorElement_eq_one_iff_mul_comm.mp
      ((map_commutatorElement q _ _).symm.trans hc)

abbrev GroupAt (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] (n : ℕ) :=
  Additive (Pi X (n+1))

end Parafree.Pro.Homology.Kan

end

/-!
## Ordinal coordinates for paths and for meridian disks
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {G : Type} [Group G] {m n : ℕ}

def clip {D : Type} (n : ℕ) (v : ℕ → D) (i : ℕ) := v (min i n)

theorem clip_eq {D : Type} {v w : ℕ → D} (h : ∀ i, i ≤ n → v i = w i) :
    clip n v = clip n w := funext fun _ => h _ (min_le_right _ _)

theorem clip_at {D : Type} (v : ℕ → D) {i : ℕ} (h : i ≤ n) : clip n v i = v i := by
  rw [clip,min_eq_left h]

@[simp] theorem clip_zero {D : Type} (n : ℕ) (v : ℕ → D) : clip n v 0 = v 0 :=
  clip_at v (Nat.zero_le _)

theorem clip_comp {D : Type} (v : ℕ → D) {f : ℕ → ℕ} (hf : Valid m n f) :
    clip m (clip n v ∘ f) = clip m (v ∘ f) :=
  clip_eq fun _ hi => clip_at v (hf.le hi)

/-- A list of partial products with specified first vertex after the base vertex. -/
abbrev Vertex (G : Type) [Group G] (n : ℕ) :=
  {v : ℕ → G // v 0 ≠ 1 ∧ clip n v = v}

/-- A nonconstant map [n] → [1]. -/
abbrev Cut (n : ℕ) :=
  {f : ℕ → ℕ // Valid n 1 f ∧ f 0 = 0 ∧ f n = 1 ∧ clip n f = f}

def root (v : ℕ → G) (i : ℕ) := (v 0)⁻¹ * v i

theorem root_zero (v : ℕ → G) : root v 0 = 1 := inv_mul_cancel _

theorem root_comp (v : ℕ → G) (f : ℕ → ℕ) :
    root (root v ∘ f) = root (v ∘ f) := by
  funext i
  simp only [root,Function.comp_apply,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem root_clip (v : ℕ → G) : root (clip n v) = clip n (root v) := by
  funext i
  simp [root,clip]

theorem clip_clip {D : Type} (n : ℕ) (v : ℕ → D) : clip n (clip n v) = clip n v :=
  clip_eq fun _ hi => clip_at _ hi

theorem clip_valid {f : ℕ → ℕ} (h : Valid n m f) : Valid n m (clip n f) := by
  refine ⟨fun _ _ hle => h.1 (min_le_min_right _ hle),?_⟩
  rw [clip_at f le_rfl]
  exact h.2

def step (k i : ℕ) := if i < k then 0 else 1

theorem step_valid (n k : ℕ) : Valid n 1 (step k) := by
  constructor
  · intro i j hij
    unfold step
    split_ifs <;> omega
  · unfold step
    split <;> omega

theorem step_ex {f : ℕ → ℕ} (h : Valid n 1 f) :
    ∃ k, k ≤ n+1 ∧ ∀ i, i ≤ n → f i = step k i := by
  by_cases hf : ∃ i, i ≤ n ∧ f i = 1
  · let k := Nat.find hf
    have hk : k ≤ n ∧ f k = 1 := Nat.find_spec hf
    refine ⟨k,by omega,fun i hi => ?_⟩
    have h₁ := h.le hi
    rw [step]
    split
    · have h₂ : f i ≠ 1 := fun he => (Nat.not_le_of_lt (by assumption : i < k))
        (Nat.find_min' hf ⟨hi,he⟩)
      omega
    · have h₂ := h.1 (show k ≤ i by omega)
      omega
  refine ⟨n+1,le_rfl,fun i hi => ?_⟩
  have h₁ := h.le hi
  have h₂ : f i ≠ 1 := fun he => hf ⟨i,hi,he⟩
  rw [step,if_pos (Nat.lt_succ_of_le hi)]
  omega

theorem cut_step (f : Cut n) :
    ∃ i : Fin n, f.val = step (i.val+1) := by
  obtain ⟨k,hk,h⟩ := step_ex f.property.1
  have h₀ := (f.property.2.1.symm.trans (h 0 (Nat.zero_le _)))
  have hn := (f.property.2.2.1.symm.trans (h n le_rfl))
  unfold step at h₀ hn
  split_ifs at h₀ hn <;> try omega
  have hp : 0 < k := by omega
  have hq : k ≤ n := by omega
  refine ⟨⟨k-1,by omega⟩,?_⟩
  rw [← f.property.2.2.2]
  funext i
  rw [clip,h _ (min_le_right _ _)]
  simp only [step]
  split_ifs <;> omega

theorem no_cut (f : Cut 0) : False := by
  obtain ⟨i,_⟩ := cut_step f
  exact Fin.elim0 i

theorem cut_card_le (n : ℕ) : Finite (Cut n) := by
  choose i hi using fun f : Cut n => cut_step f
  exact Finite.of_injective i (fun x y h => Subtype.ext (by rw [hi x,hi y,h]))

end Parafree.Pro.Homology.Kan

end

/-!
## Kan loop group of a bar construction with meridian disks
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {G α : Type} [Group G] (μ : α → G) {l m n : ℕ}

inductive Generator (μ : α → G) (n : ℕ)
  | bar : Vertex G n → Generator μ n
  | disk : α → Cut n → Generator μ n

/-- Loop group with one disk attached at each specified edge. -/
abbrev Loop (μ : α → G) (n : ℕ) := FreeGroup (Generator μ n)

open scoped Classical in
def path (n : ℕ) (v : ℕ → G) : Loop μ n :=
  if h : v 0 = 1 then 1 else FreeGroup.of
    (.bar ⟨clip n v,by rw [clip_zero]; exact h,clip_clip _ _⟩)

theorem path_of (v : Vertex G n) :
    path μ n v.val = FreeGroup.of (.bar v) := by
  rw [path,dif_neg v.property.1]
  exact congrArg (fun u => FreeGroup.of (Generator.bar (μ := μ) u)) (Subtype.ext v.property.2)

theorem path_triv {v : ℕ → G} (h : v 0 = 1) : path μ n v = 1 := by rw [path,dif_pos h]

theorem path_eq {v w : ℕ → G} (h : ∀ i, i ≤ n → v i = w i) :
    path μ n v = path μ n w := by
  by_cases he : v 0 = 1
  · rw [path_triv μ he,path_triv μ ((h 0 (Nat.zero_le _)).symm.trans he)]
  have he' : w 0 ≠ 1 := (h 0 (Nat.zero_le _)) ▸ he
  rw [path,dif_neg he,path,dif_neg he']
  exact congrArg (fun u => FreeGroup.of (Generator.bar (μ := μ) u)) (Subtype.ext (clip_eq h))

def point (n : ℕ) (g : G) : Loop μ n := path μ n fun _ => g

open scoped Classical in
def disk (n : ℕ) (a : α) (f : ℕ → ℕ) : Loop μ n :=
  if h : f 0 = 1 then point μ n (μ a)
  else if h' : f n = 0 then 1
  else if hc : Valid n 1 f then FreeGroup.of (.disk a
    ⟨clip n f,clip_valid hc,by rw [clip_zero]; have := hc.le (Nat.zero_le _); omega,
      by rw [clip_at f le_rfl]; have := hc.2; omega,clip_clip n f⟩)
  else 1

theorem disk_of (a : α) (f : Cut n) :
    disk μ n a f.val = FreeGroup.of (.disk a f) := by
  rw [disk,dif_neg (by rw [f.property.2.1]; decide),dif_neg (by rw [f.property.2.2.1]; decide),
    dif_pos f.property.1]
  exact congrArg (fun u => FreeGroup.of (Generator.disk (μ := μ) a u))
    (Subtype.ext f.property.2.2.2)

theorem disk_start (a : α) {f : ℕ → ℕ} (h : f 0 = 1) :
    disk μ n a f = point μ n (μ a) := by rw [disk,dif_pos h]

theorem disk_end (a : α) {f : ℕ → ℕ} (hf : Valid n 1 f) (h : f n = 0) :
    disk μ n a f = 1 := by
  have hn := hf.1 (Nat.zero_le n)
  rw [disk,dif_neg (by omega),dif_pos h]

theorem disk_eq (a : α) {f g : ℕ → ℕ} (hf : Valid n 1 f) (hg : Valid n 1 g)
    (h : ∀ i, i ≤ n → f i = g i) : disk μ n a f = disk μ n a g := by
  have h₀ := h 0 (Nat.zero_le _)
  have hn := h n le_rfl
  by_cases he : f 0 = 1
  · rw [disk_start μ a he,disk_start μ a (h₀.symm.trans he)]
  by_cases ht : f n = 0
  · rw [disk_end μ a hf ht,disk_end μ a hg (hn.symm.trans ht)]
  have he' : g 0 ≠ 1 := by omega
  have ht' : g n ≠ 0 := by omega
  rw [disk,dif_neg he,dif_neg ht,dif_pos hf,disk,dif_neg he',dif_neg ht',dif_pos hg]
  exact congrArg (fun u => FreeGroup.of (Generator.disk (μ := μ) a u))
    (Subtype.ext (clip_eq h))

def restrict (m n : ℕ) (f : ℕ → ℕ) : Loop μ n →* Loop μ m :=
  FreeGroup.lift fun
    | .bar v => path μ m (v.val ∘ f) * (path μ m (root v.val ∘ f))⁻¹
    | .disk a t => disk μ m a (t.val ∘ f)

theorem restrict_path {f : ℕ → ℕ} (h : Valid m n f) (v : ℕ → G) :
    restrict μ m n f (path μ n v) = path μ m (v ∘ f) * (path μ m (root v ∘ f))⁻¹ := by
  by_cases hv : v 0 = 1
  · have he : root v = v := funext fun i => by simp [root,hv]
    rw [path_triv μ hv,map_one,he,mul_inv_cancel]
  rw [path,dif_neg hv,restrict,FreeGroup.lift_apply_of]
  change path μ m (clip n v ∘ f) * (path μ m (root (clip n v) ∘ f))⁻¹ = _
  rw [root_clip,path_eq μ (v := clip n v ∘ f) (w := v ∘ f) (fun _ hi => clip_at _ (h.le hi)),
    path_eq μ (v := clip n (root v) ∘ f) (w := root v ∘ f) (fun _ hi => clip_at _ (h.le hi))]

theorem restrict_point {f : ℕ → ℕ} (h : Valid m n f) (g : G) :
    restrict μ m n f (point μ n g) = point μ m g := by
  rw [point,restrict_path μ h,path_triv μ (v := root (fun _ => g) ∘ f) (by simp [root]),
    inv_one,mul_one]
  rfl

theorem restrict_disk {f : ℕ → ℕ} (h : Valid m n f)
    (a : α) {t : ℕ → ℕ} (ht : Valid n 1 t) :
    restrict μ m n f (disk μ n a t) = disk μ m a (t ∘ f) := by
  by_cases hs : t 0 = 1
  · have hk := ht.1 (Nat.zero_le (f 0))
    have hj := ht.le (h.le (Nat.zero_le _))
    rw [disk_start μ a hs,restrict_point μ h,disk_start μ a (show (t ∘ f) 0 = 1 by
      rw [Function.comp_apply]; omega)]
  by_cases he : t n = 0
  · have hk := ht.1 h.2
    rw [disk_end μ a ht he,map_one,disk_end μ a (ht.comp h) (by rw [Function.comp_apply]; omega)]
  rw [disk,dif_neg hs,dif_neg he,dif_pos ht,restrict,FreeGroup.lift_apply_of]
  exact disk_eq μ a ((clip_valid ht).comp h) (ht.comp h) fun _ hi => clip_at _ (h.le hi)

theorem restrict_comp {f g : ℕ → ℕ} (hf : Valid m n f) (hg : Valid l m g) :
    (restrict μ l m g).comp (restrict μ m n f) = restrict μ l n (f ∘ g) := by
  apply FreeGroup.ext_hom
  intro u
  rw [MonoidHom.comp_apply]
  cases u with
  | bar v =>
    rw [← path_of,restrict_path μ hf,map_mul,map_inv,restrict_path μ hg,
      restrict_path μ hg,restrict_path μ (hf.comp hg),root_comp,mul_inv_rev,
      Function.comp_assoc,Function.comp_assoc]
    simp only [inv_inv,mul_assoc,inv_mul_cancel_left]
  | disk a t =>
    rw [← disk_of,restrict_disk μ hf a t.property.1,restrict_disk μ hg a (t.property.1.comp hf),
      restrict_disk μ (hf.comp hg) a t.property.1,Function.comp_assoc]

end Parafree.Pro.Homology.Kan

end

/-!
## Face formulas and the simplicial identities for the loop model
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {G α : Type} [Group G] (μ : α → G) {l m n : ℕ}

theorem restrict_clip {f : ℕ → ℕ} (hf : Valid m n f) :
    restrict μ m n (clip m f) = restrict μ m n f := by
  apply FreeGroup.ext_hom
  intro z
  cases z with
  | bar v =>
    rw [← path_of,restrict_path μ (clip_valid hf),restrict_path μ hf]
    congr 1
    · exact path_eq μ fun i hi => by rw [Function.comp_apply,clip_at f hi,Function.comp_apply]
    · apply congrArg Inv.inv
      exact path_eq μ fun i hi => by rw [Function.comp_apply,clip_at f hi,Function.comp_apply]
  | disk a t =>
    rw [← disk_of,restrict_disk μ (clip_valid hf) a t.property.1,
      restrict_disk μ hf a t.property.1]
    exact disk_eq μ a (t.property.1.comp (clip_valid hf)) (t.property.1.comp hf)
      fun i hi => by rw [Function.comp_apply,clip_at f hi,Function.comp_apply]

instance loopSimplicial : Simplicial (Loop μ) where
  pull m n f := restrict μ m n (clip m f)
  congr f g h := by rw [clip_eq h]
  ident n := by
    rw [restrict_clip μ (show Valid n n id from ⟨monotone_id,le_rfl⟩)]
    apply FreeGroup.ext_hom
    intro u
    cases u with
    | bar v =>
      rw [← path_of,restrict_path μ (show Valid n n id from ⟨monotone_id,le_rfl⟩),
        Function.comp_id,Function.comp_id,path_triv μ (root_zero _),inv_one,mul_one]
      rfl
    | disk a t =>
      rw [← disk_of,restrict_disk μ (show Valid n n id from ⟨monotone_id,le_rfl⟩) a t.property.1,
        Function.comp_id]
      rfl
  trans hf hg := by
    rw [restrict_clip μ hg,restrict_clip μ hf,restrict_clip μ (hf.comp hg),restrict_comp μ hf hg]

theorem res_path {f : ℕ → ℕ} (hf : Valid m n f) (v : ℕ → G) :
    res m f (path μ n v) = path μ m (v ∘ f) * (path μ m (root v ∘ f))⁻¹ := by
  change restrict μ m n (clip m f) _ = _
  rw [restrict_clip μ hf,restrict_path μ hf]

theorem res_disk {f : ℕ → ℕ} (hf : Valid m n f) (a : α) {t : ℕ → ℕ} (ht : Valid n 1 t) :
    res m f (disk μ n a t) = disk μ m a (t ∘ f) := by
  change restrict μ m n (clip m f) _ = _
  rw [restrict_clip μ hf,restrict_disk μ hf a ht]

theorem d_zero_path (v : ℕ → G) :
    d 0 (path μ (n+1) v) =
      path μ n (v ∘ Nat.succ) * (path μ n (root v ∘ Nat.succ))⁻¹ := by
  rw [d,res_path μ (skip_valid _ _),show skip 0 = Nat.succ from
    funext fun _ => if_neg (Nat.not_lt_zero _)]

theorem d_pos_path (i : ℕ) (v : ℕ → G) :
    d (i+1) (path μ (n+1) v) = path μ n (v ∘ skip (i+1)) := by
  rw [d,res_path μ (skip_valid _ _),path_triv μ (show (root v ∘ skip (i+1)) 0 = 1 by
    rw [Function.comp_apply,skip,if_pos (by omega),root_zero]),inv_one,mul_one]

theorem d_point (i : ℕ) (g : G) : d i (point μ (n+1) g) = point μ n g := by
  change restrict μ _ _ _ _ = _
  rw [restrict_clip μ (skip_valid _ _),restrict_point μ (skip_valid _ _)]

abbrev slit (n : ℕ) (a : α) (j : ℕ) : Loop μ n := disk μ n a (step j)

theorem slit_zero (a : α) : slit μ n a 0 = point μ n (μ a) :=
  disk_start μ a (by simp [step])

theorem slit_large (a : α) {k : ℕ} (hk : n < k) : slit μ n a k = 1 :=
  disk_end μ a (step_valid _ _) (if_pos hk)

theorem d_slit (i : ℕ) (a : α) (j : ℕ) :
    d i (slit μ (n+1) a (j+1)) = if i ≤ j then slit μ n a j else slit μ n a (j+1) := by
  rw [d,slit,res_disk μ (skip_valid _ _) a (step_valid _ _)]
  split
  · apply disk_eq μ a ((step_valid _ _).comp (skip_valid _ _)) (step_valid _ _)
    intro k hk
    simp only [Function.comp_apply,step,skip]
    split_ifs <;> omega
  · apply disk_eq μ a ((step_valid _ _).comp (skip_valid _ _)) (step_valid _ _)
    intro k hk
    simp only [Function.comp_apply,step,skip]
    split_ifs <;> omega

/-- It suffices to check a subgroup property on paths and cuts. -/
@[elab_as_elim]
theorem induction {motive : Loop μ n → Prop} (x : Loop μ n) (one : motive 1)
    (mul : ∀ a b, motive a → motive b → motive (a*b))
    (inv : ∀ a, motive a → motive a⁻¹)
    (bar : ∀ v, motive (path μ n v))
    (disk : ∀ a i, i < n → motive (slit μ n a (i+1))) : motive x := by
  refine FreeGroup.induction_on x one ?_ (fun u => inv (FreeGroup.of u)) mul
  intro u
  cases u with
  | bar v => rw [← path_of]; exact bar _
  | disk a t =>
    obtain ⟨i,hi⟩ := cut_step t
    rw [← disk_of,hi]
    exact disk a i.val i.isLt

end Parafree.Pro.Homology.Kan

end

/-!
## The fundamental group of the attached bar construction
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {G α : Type} [Group G] (μ : α → G)

theorem endpoints {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] (x : X 1) :
    q (d 0 x) = q (d 1 x) :=
  q_eq x rfl rfl (fun i hi h => by omega) (Subgroup.mem_top _)

theorem path0 (v : ℕ → G) : path μ 0 v = point μ 0 (v 0) := by
  apply path_eq
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]

def toPi : G →* ModB (Loop μ) 0 where
  toFun g := q (point μ 0 g)
  map_one' := by rw [point,path_triv μ rfl,map_one]
  map_mul' x y := by
    let v : ℕ → G := fun i => if i = 0 then x else x*y
    have h := endpoints (path μ 1 v)
    rw [d_zero_path,d_pos_path  μ 0,map_mul,map_inv,path0,path0,path0] at h
    have h0 : (v ∘ skip 1) 0 = x := rfl
    have h1 : (v ∘ Nat.succ) 0 = x*y := rfl
    have h2 : (root v ∘ Nat.succ) 0 = y := inv_mul_cancel_left x y
    rw [h0,h1,h2] at h
    exact mul_inv_eq_iff_eq_mul.mp h

theorem kills (a : α) : toPi μ (μ a) = 1 := by
  have h := endpoints (slit μ 1 a 1)
  rw [d_slit,d_slit,if_pos le_rfl,if_neg (by decide : ¬ 1 ≤ 0),slit_zero,
    slit_large μ a (by decide : 0 < 1),map_one] at h
  exact h

theorem toPi_surjective : Function.Surjective (toPi μ) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (B (Loop μ) 0) z
  change ∃ g, toPi μ g = q x
  induction x using Kan.induction μ with
  | one => exact ⟨1,(map_one _).trans (map_one _).symm⟩
  | mul x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a*b,by rw [map_mul,map_mul,ha,hb]⟩
  | inv x hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨a⁻¹,by rw [map_inv,map_inv,ha]⟩
  | bar v => exact ⟨v 0,by rw [path0]; rfl⟩
  | disk a i hi => omega

def Connected (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X] : Prop :=
  ∀ x : X 0, x ∈ B X 0

theorem connected {j : FreeGroup α →* G} (hn : Subgroup.normalClosure (Set.range j) = ⊤) :
    Connected (Loop (j ∘ FreeGroup.of)) := by
  let μ := j ∘ FreeGroup.of
  have he : (toPi μ).comp j = 1 :=
    FreeGroup.ext_hom _ _ fun a => kills μ a
  have hk : Subgroup.normalClosure (Set.range j) ≤ (toPi μ).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun he x
  rw [hn] at hk
  intro x
  apply q_one.mp
  obtain ⟨g,hg⟩ := toPi_surjective μ (q x)
  exact hg.symm.trans (hk (Subgroup.mem_top g))

/-- The fundamental group in the loop construction. -/
theorem simply_connected {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X]
    (h : Connected X) : Subsingleton (Pi X 0) := by
  have he (z : Pi X 0) : z = 1 := by
    obtain ⟨x,rfl⟩ := cls_surj z
    exact cls_one.mpr (h x.val)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

abbrev space (α : Type) := Loop (unit (FreeGroup α) ∘ FreeGroup.of)
/-- The positive homotopy groups with the space index shifted by two. -/
abbrev higher (α : Type) (n : ℕ) := GroupAt (space α) n

theorem orr_connected (α : Type) [Finite α] : Connected (space α) :=
  connected (normal_generation _)

theorem orr_pi_one (α : Type) [Finite α] : Subsingleton (Pi (space α) 0) :=
  simply_connected (orr_connected α)

end Parafree.Pro.Homology.Kan

end

/-!
## Moving a single face and killing complementary commutators
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped commutatorElement

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

theorem sphere {i : ℕ} (hi : i ≤ n+1) {w : X (n+1)}
    (hw : ∀ j, j ≤ n+1 → j ≠ i → d j w = 1) : d i w ∈ Z X n := by
  cases n with
  | zero => exact Subgroup.mem_top _
  | succ n =>
    refine mem_Z.mpr fun j hj => ?_
    by_cases h : i ≤ j
    · rw [← dd h,hw (j+1) (by omega) (by omega),map_one]
    cases i with
    | zero => omega
    | succ k =>
      rw [dd (show j ≤ k by omega),hw j (by omega) (by omega),map_one]

theorem single_face {i : ℕ} (hi : i ≤ n+1) {w : X (n+1)}
    (hw : ∀ j, j ≤ n+1 → j ≠ i → d j w = 1) : q (d i w) = 1 := by
  induction i generalizing w with
  | zero =>
    exact q_one.mpr (mem_B.mpr ⟨w,fun j hj => hw _ (by omega) (by omega),rfl⟩)
  | succ i ih =>
    let z := d (i+1) w
    have hz : z ∈ Z X n := sphere hi hw
    let t := s i z * w⁻¹
    have h : i ≤ n := by omega
    have ht : d i t = z := by
      rw [show t = s i z * w⁻¹ from rfl,map_mul,ds h,map_inv,hw _ (by omega) (by omega),
        inv_one,mul_one]
    change q z = 1
    rw [← ht]
    apply ih (by omega)
    intro j hj hj'
    rw [show t = s i z * w⁻¹ from rfl,map_mul,map_inv]
    by_cases he : j = i+1
    · subst j
      rw [ds' h]
      exact mul_inv_cancel _
    rw [hw _ hj he,inv_one,mul_one]
    cases n with
    | zero => omega
    | succ n =>
      by_cases hlt : j < i
      · cases i with
        | zero => omega
        | succ k =>
          rw [ds_lt (show j ≤ k by omega) (by omega),mem_Z.mp hz _ (by omega),map_one]
      cases j with
      | zero => omega
      | succ k =>
        rw [ds_gt (show i < k by omega) (by omega),mem_Z.mp hz _ (by omega),map_one]

theorem paired {i : ℕ} (hi : i ≤ n) {x y : X (n+1)}
    (hx : d i x = 1) (hy : d (i+1) y = 1)
    (h : ∀ j, j ≤ n+1 → d j x = 1 ∨ d j y = 1) :
    Commute (q x) (q y) := by
  let w := ⁅s (i+1) x,s i y⁆
  have hh : d (i+1) w = ⁅x,y⁆ := by
    rw [show w = ⁅s (i+1) x,s i y⁆ from rfl,map_commutatorElement,
      ds (Nat.succ_le_succ hi),ds' (Nat.le_succ_of_le hi)]
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_commutatorElement,← hh]
  apply single_face (by omega)
  intro j hj hn
  change d j ⁅s (i+1) x,s i y⁆ = 1
  rw [map_commutatorElement]
  by_cases he : j = i
  · subst j
    rw [ds_lt le_rfl hi,hx,map_one]
    simp
  by_cases he' : j = i+2
  · subst j
    rw [ds_gt (show i < i+1 by omega) hi,hy,map_one]
    simp
  by_cases hj' : j < i
  · cases i with
    | zero => omega
    | succ i =>
      rw [ds_lt (show j ≤ i+1 by omega) hi,ds_lt (show j ≤ i by omega) (by omega)]
      rcases h j (by omega) with hz|hz <;> simp [hz]
  cases j with
  | zero => omega
  | succ j =>
    rw [ds_gt (show i+1 < j by omega) (by omega),ds_gt (show i < j by omega) hi]
    rcases h j (by omega) with hz|hz <;> simp [hz]

theorem pair01 {x y : X 1} (hx : d 0 x = 1) (hy : d 1 y = 1) : Commute (q x) (q y) := by
  refine paired (n := 0) le_rfl hx hy fun j hj => ?_
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact Or.inl hx
  · exact Or.inr hy

theorem pair012 {x y : X 2} (hx : d 0 x = 1) (hy : d 1 y = 1)
    (hz : d 2 x = 1 ∨ d 2 y = 1) : Commute (q x) (q y) := by
  refine paired (show 0 ≤ 1 by decide) hx hy fun j hj => ?_
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl hx
  · exact Or.inr hy
  · exact hz

theorem pair120 {x y : X 2} (hx : d 1 x = 1) (hy : d 2 y = 1)
    (hz : d 0 x = 1 ∨ d 0 y = 1) : Commute (q x) (q y) := by
  refine paired (show 1 ≤ 1 by decide) hx hy fun j hj => ?_
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact hz
  · exact Or.inl hx
  · exact Or.inr hy

end Parafree.Pro.Homology.Kan

end

/-!
## Transporting edges to cycles in a connected simplicial group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable (X : ℕ → Type) [∀ n, Group (X n)] [Simplicial X]

structure Paths where
  up : X 0 →* X 1
  left (x : X 0) : d 0 (up x) = x
  right (x : X 0) : d 1 (up x) = 1

variable {X}

theorem paths_of_connected [IsFreeGroup (X 0)] (h : Connected X) : Nonempty (Paths X) := by
  choose v hv ht using fun x : X 0 => mem_B.mp (h x)
  let a := IsFreeGroup.lift (fun i : IsFreeGroup.Generators (X 0) => v (IsFreeGroup.of i))
  have he : (d 0).comp a = MonoidHom.id _ := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show a = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    exact ht _
  have hf : (d 1).comp a = 1 := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show a = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    exact hv _ 0 le_rfl
  exact ⟨a,fun x => DFunLike.congr_fun he x,fun x => DFunLike.congr_fun hf x⟩

namespace Paths

variable (p : Paths X)

def back (a : X 0) := (p.up a)⁻¹ * s 0 a

theorem back0 (a : X 0) : d 0 (p.back a) = 1 := by
  rw [back,map_mul,map_inv,p.left,ds_zero,inv_mul_cancel]

theorem back1 (a : X 0) : d 1 (p.back a) = a := by
  rw [back,map_mul,map_inv,p.right,ds_one,inv_one,one_mul]

theorem back_mul (x y : X 0) : q (p.back (x*y)) = q (p.back x) * q (p.back y) := by
  have he := (pair01 (p.back0 x) (p.right y)).symm.inv_left.eq
  rw [back,map_mul p.up,map_mul (s 0),mul_inv_rev,mul_assoc,← mul_assoc (p.up x)⁻¹,
    show (p.up x)⁻¹ * s 0 x = p.back x from rfl,map_mul,map_mul,map_inv,← mul_assoc,he,
    mul_assoc,← map_inv,← map_mul q (p.up y)⁻¹]
  rfl

def ends (x : X 1) := p.up (d 0 x) * p.back (d 1 x)

theorem ends_zero (x : X 1) : d 0 (p.ends x) = d 0 x := by
  rw [ends,map_mul,p.left,p.back0,mul_one]

theorem ends_one (x : X 1) : d 1 (p.ends x) = d 1 x := by
  rw [ends,map_mul,p.right,p.back1,one_mul]

theorem ends_mul (x y : X 1) : q (p.ends (x*y)) = q (p.ends x) * q (p.ends y) := by
  simp only [ends,map_mul,p.back_mul]
  have h := (pair01 (p.back0 (d 1 x)) (p.right (d 0 y))).eq
  simp only [mul_assoc,← mul_assoc (q (p.back (d 1 x))) (q (p.up (d 0 y))),h]

def closing (x : X 1) : Z X 1 := ⟨x * (p.ends x)⁻¹,by
  refine mem_Z.mpr fun i hi => ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    simp [p.ends_zero,p.ends_one]⟩

theorem commute_ends (x : X 1) (z : Z X 1) : Commute (q (p.ends x)) (q z.val) := by
  rw [ends,map_mul]
  exact ((pair01 (mem_Z.mp z.property 0 (by decide)) (p.right _)).symm).mul_left
    (pair01 (p.back0 _) (mem_Z.mp z.property 1 le_rfl))

def transport : X 1 →* Pi X 1 where
  toFun x := cls (p.closing x)
  map_one' := by
    apply Subtype.ext
    change q (1 * (p.ends 1)⁻¹) = 1
    simp [ends,back]
  map_mul' x y := by
    apply Subtype.ext
    change q (x*y * (p.ends (x*y))⁻¹) = q (x * (p.ends x)⁻¹) * q (p.closing y).val
    rw [map_mul,map_mul,map_inv,p.ends_mul,mul_inv_rev,map_mul,map_inv,mul_assoc,
      ← mul_assoc (q y),← map_inv,← map_mul,show y * (p.ends y)⁻¹ = (p.closing y).val from rfl,
      mul_assoc,(p.commute_ends x (p.closing y)).inv_left.eq]

theorem transport_cycle (z : Z X 1) : p.transport z.val = cls z := by
  apply Subtype.ext
  change q (z.val * (p.ends z.val)⁻¹) = q z.val
  simp [ends,back,mem_Z.mp z.property 0 (by decide),mem_Z.mp z.property 1 le_rfl]

theorem transport_s (a : X 0) : p.transport (s 0 a) = 1 := by
  apply Subtype.ext
  change q (s 0 a * (p.ends (s 0 a))⁻¹) = 1
  simp [ends,back]

theorem transport_N (x : X 2) (h₁ : d 1 x = 1) (h₂ : d 2 x = 1) :
    p.transport (d 0 x) = 1 := by
  have hx : d 0 x ∈ B X 1 := by
    refine mem_B.mpr ⟨x,fun i hi => ?_,rfl⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact h₁
    · exact h₂
  exact (p.transport_cycle ⟨_,B_le X 1 hx⟩).trans (cls_one.mpr hx)

theorem transport_boundary (x : X 2) :
    p.transport (d 1 x) = p.transport (d 0 x) * p.transport (d 2 x) := by
  let y := x * (s 1 (d 2 x))⁻¹
  have hy : d 2 y = 1 := by
    simp [y,ds' (show 1 ≤ 1 by decide)]
  let z := y * (s 0 (d 1 y))⁻¹
  have h₁ : d 1 z = 1 := by simp [z]
  have h₂ : d 2 z = 1 := by
    simp only [z,map_mul,map_inv,hy,ds_gt (show 0 < 1 by decide) le_rfl,
      ← dd (show 1 ≤ 1 by decide),map_one,inv_one,mul_one]
  have he := p.transport_N z h₁ h₂
  rw [show z = y * (s 0 (d 1 y))⁻¹ from rfl,map_mul,map_inv,ds_zero,map_mul,map_inv,
    mul_inv_eq_one] at he
  simp only [y,map_mul,map_inv,ds_lt (i := 0) (j := 0) le_rfl le_rfl,
    ds (show 1 ≤ 1 by decide),p.transport_s,inv_one,mul_one] at he
  exact mul_inv_eq_iff_eq_mul.mp he.symm

end Paths

end Parafree.Pro.Homology.Kan

end
