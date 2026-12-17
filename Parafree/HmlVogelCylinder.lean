module

public import Parafree.HmlVogelRecognition
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Filling full boundaries in an aspherical simplicial group
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}

/-- The order on the faces is the one used by `Kan.mem_B`. -/
theorem join (y z : Y 0) (h : q y = q z) : ∃ t : Y 1, d 0 t = y ∧ d 1 t = z := by
  have he : y * z⁻¹ ∈ B Y 0 := q_one.mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
  obtain ⟨x,hx,hx'⟩ := mem_B.mp he
  refine ⟨x * s 0 z,?_,?_⟩
  · rw [map_mul,hx',ds le_rfl,mul_assoc,inv_mul_cancel,mul_one]
  rw [map_mul,hx 0 le_rfl,one_mul,ds' le_rfl]

theorem complete (h : Subsingleton (Pi Y (n+1))) (f : ℕ → Y (n+1))
    (hf : ∀ i j, i ≤ j → j ≤ n+1 → d i (f (j+1)) = d j (f i)) :
    ∃ z, ∀ j ≤ n+2, d j z = f j := by
  obtain ⟨y,hy⟩ := fill (X := Y) (f := f) (Nat.zero_le (n+2)) (fun i j hi hj _ _ =>
    hf i j hi hj)
  have he : f 0 * (d 0 y)⁻¹ ∈ Z Y (n+1) := by
    refine mem_Z.mpr (fun i hi => ?_)
    rw [map_mul,map_inv,← dd (Nat.zero_le i),hy _ (by omega) (by omega),
      hf _ _ (by omega) hi,mul_inv_cancel]
  have hb : f 0 * (d 0 y)⁻¹ ∈ B Y (n+1) :=
    (cls_one (x := ⟨_,he⟩)).mp (Subsingleton.elim _ _)
  obtain ⟨x,hx,hx'⟩ := mem_B.mp hb
  refine ⟨x*y,fun j hj => ?_⟩
  cases j with
  | zero => rw [map_mul,hx',mul_assoc,inv_mul_cancel,mul_one]
  | succ i => rw [map_mul,hx _ (by omega),one_mul,hy _ hj (by omega)]

/-- A nondecreasing binary string is specified by the number of initial
zeros. We allow all natural cuts, constant on the tail after the last vertex. -/
def cut (i k : ℕ) := if i < k then k-1 else k
def rep (i k : ℕ) := if i < k then k+1 else k

theorem cut_cut {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    cut i (cut (j+1) k) = cut j (cut i k) := by
  unfold cut
  split_ifs <;> omega

theorem cut_rep (i k : ℕ) : cut i (rep i k) = k := by
  unfold cut rep
  split_ifs <;> omega

theorem cut_rep_succ (i k : ℕ) : cut (i+1) (rep i k) = k := by
  unfold cut rep
  split_ifs <;> omega

theorem cut_rep_lt {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    cut i (rep (j+1) k) = rep j (cut i k) := by
  unfold cut rep
  split_ifs <;> omega

theorem cut_rep_gt {i j : ℕ} (h : i < j) (k : ℕ) :
    cut (j+1) (rep i k) = rep i (cut j k) := by
  unfold cut rep
  split_ifs <;> omega

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## Extending a map and interpolating two maps by the same construction
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}

/-- With `fixed` false we construct an arbitrary lift of the prescribed
map on components. With it true both ends of a homotopy are prescribed. -/
structure Data (S : Shape) (Y : ℕ → Type) [∀ i, Group (Y i)] [Simplicial Y] where
  aim : π S.Loops →* π Y
  fixed : Prop
  left : Morph S.Loops Y
  right : Morph S.Loops Y
  first : fixed → πmap left = aim
  last : fixed → πmap right = aim
  high (i : ℕ) : Subsingleton (Pi Y (i+1))

abbrev Row (S : Shape) (Y : ℕ → Type) [∀ i, Group (Y i)] (n : ℕ) :=
  ℕ → S.Loops n →* Y n

variable {C : Data S Y} {a : Row S Y n}

structure Ends (C : Data S Y) (a : Row S Y n) : Prop where
  left : C.fixed → a 0 = C.left.map n
  right : C.fixed → ∀ k, n < k → a k = C.right.map n

structure Next (a : Row S Y n) (b : Row S Y (n+1)) : Prop where
  face (i : ℕ) (hi : i ≤ n+1) (k : ℕ) (x : S.Loops (n+1)) :
    d i (b k x) = a (cut i k) (d i x)
  degen (i : ℕ) (hi : i ≤ n) (k : ℕ) (x : S.Loops n) :
    b (rep i k) (s i x) = s i (a k x)

def Prior (C : Data S Y) : {i : ℕ} → Row S Y i → Prop
  | 0, a => ∀ k x, q (a k x) = C.aim (q x)
  | _+1, a => ∃ b, Next b a

theorem start (C : Data S Y) : ∃ a : Row S Y 0, Ends C a ∧ Prior C a := by
  classical
  by_cases hf : C.fixed
  · let a : Row S Y 0 := fun k => if k = 0 then C.left.map 0 else C.right.map 0
    refine ⟨a,⟨fun _ => by simp [a],fun _ _ hk => by simp [a,hk.ne']⟩,?_⟩
    intro k x
    unfold a
    split
    · exact DFunLike.congr_fun (C.first hf) (q x)
    exact DFunLike.congr_fun (C.last hf) (q x)
  choose g hg using fun j : S.Letters 0 =>
    QuotientGroup.mk'_surjective (B Y 0) (C.aim (q (FreeGroup.of j)))
  have he : q.comp (FreeGroup.lift g) = C.aim.comp q := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact hg j
  exact ⟨fun _ => FreeGroup.lift g,⟨fun h => False.elim (hf h),fun h => False.elim (hf h)⟩,
    fun _ x => DFunLike.congr_fun he x⟩

theorem faces (h : Prior C a) (k : ℕ) (x : S.Loops (n+1)) :
    ∃ z, ∀ i ≤ n+1, d i z = a (cut i k) (d i x) := by
  cases n with
  | zero =>
    obtain ⟨z,h₀,h₁⟩ := join (a (cut 0 k) (d 0 x)) (a (cut 1 k) (d 1 x))
      (by rw [h,h,coequal])
    refine ⟨z,fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
  | succ n =>
    obtain ⟨b,hb⟩ := h
    apply complete (C.high n) (fun i => a (cut i k) (d i x))
    intro i j hi hj
    rw [hb.face _ (by omega),hb.face _ hj,dd hi,cut_cut hi]

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## Compatibility of prescribed values on degenerate simplices of the cylinder
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


theorem compare_lt (ha : Prior C a) {i j k l : ℕ} (h : i < j) (hj : j ≤ n)
    (ht : rep i k = rep j l) {x y : S.Loops n} (he : s i x = s j y) :
    s i (a k x) = s j (a l y) := by
  cases n with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨b,hb⟩ := ha
      have hl : x = s j (d i y) := by
        rw [← ds (h.le.trans hj) x,he,ds_lt (by omega : i ≤ j) (by omega)]
      have hr : y = s i (d i y) := by
        have hh := congrArg (d (j+2)) he
        rw [ds' hj,ds_gt (by omega : i < j+1) (by omega),hl,ds' (by omega : j ≤ n)] at hh
        exact hh.symm
      have hk : k = rep j (cut i l) := by
        rw [← cut_rep i k,ht,cut_rep_lt (by omega)]
      have hh : l = rep i (cut i l) := by
        unfold rep cut at *
        split_ifs at * <;> omega
      conv_lhs => rw [hl,hk,hb.degen _ (by omega)]
      conv_rhs => rw [hr,hh,hb.degen _ (by omega)]
      exact ss (by omega) (by omega) _

theorem agree (ha : Prior C a) {i j k l : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (ht : rep i k = rep j l) {x y : S.Loops n} (he : s i x = s j y) :
    s i (a k x) = s j (a l y) := by
  rcases lt_trichotomy i j with h|h|h
  · exact compare_lt ha h hj ht he
  · subst j
    rw [show x = y by rw [← ds hi x,← ds hi y,he],
      show k = l by rw [← cut_rep i k,ht,cut_rep]]
  · exact (compare_lt ha h hi ht.symm he.symm).symm

theorem deg_face (ha : Prior C a) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n+1)
    (k : ℕ) (x : S.Loops n) :
    d j (s i (a k x)) = a (cut j (rep i k)) (d j (s i x)) := by
  by_cases h : j = i
  · subst j
    rw [ds hi,ds hi,cut_rep]
  by_cases h' : j = i+1
  · subst j
    rw [ds' hi,ds' hi,cut_rep_succ]
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨b,hb⟩ := ha
    by_cases hji : j < i
    · cases i with
      | zero => omega
      | succ i =>
        rw [ds_lt (by omega : j ≤ i) (by omega),ds_lt (by omega : j ≤ i) (by omega),
          hb.face _ (by omega),cut_rep_lt (by omega),hb.degen _ (by omega)]
    cases j with
    | zero => omega
    | succ j =>
      rw [ds_gt (by omega : i < j) (by omega),ds_gt (by omega : i < j) (by omega),
        hb.face _ (by omega),cut_rep_gt (by omega),hb.degen _ (by omega)]

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## Consistent choices on all generators of the cylinder
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


structure Value (C : Data S Y) (a : Row S Y n) (k : ℕ) (x : S.Loops (n+1)) (z : Y (n+1)) :
    Prop where
  left : C.fixed → k = 0 → z = C.left.map (n+1) x
  right : C.fixed → n+1 < k → z = C.right.map (n+1) x
  erase : x = 1 → z = 1
  face : ∀ i ≤ n+1, d i z = a (cut i k) (d i x)
  degen : ∀ i ≤ n, ∀ l, k = rep i l → ∀ y, x = s i y → z = s i (a l y)

theorem prescribe (ha : Prior C a) (he : Ends C a) (k : ℕ) (x : S.Loops (n+1)) :
    ∃ z, Value C a k x z := by
  by_cases h : C.fixed ∧ k = 0
  · obtain ⟨h,rfl⟩ := h
    refine ⟨C.left.map _ x,fun _ _ => rfl,fun _ hi => by omega,fun hx => by
      rw [hx,map_one],?_,?_⟩
    · intro i _
      rw [← Morph.face,show cut i 0 = 0 from rfl,he.left h]
    intro i hi l hl y hy
    have hu : l = 0 := by unfold rep at hl; split at hl <;> omega
    rw [hu,he.left h,hy,C.left.degen hi]
  by_cases g : C.fixed ∧ n+1 < k
  · obtain ⟨g,hg⟩ := g
    refine ⟨C.right.map _ x,fun _ hh => by omega,fun _ _ => rfl,fun hx => by
      rw [hx,map_one],?_,?_⟩
    · intro i _
      rw [← Morph.face,he.right g _ (by unfold cut; split <;> omega)]
    intro i hi l hl y hy
    have hu : n < l := by unfold rep at hl; split at hl <;> omega
    rw [he.right g _ hu,hy,C.right.degen hi]
  have hl (z) : C.fixed → k = 0 → z = C.left.map (n+1) x :=
    fun hh hk => False.elim (h ⟨hh,hk⟩)
  have hr (z) : C.fixed → n+1 < k → z = C.right.map (n+1) x :=
    fun hh hk => False.elim (g ⟨hh,hk⟩)
  by_cases hz : x = 1
  · refine ⟨1,hl _,hr _,fun _ => rfl,fun i hi => by rw [hz,map_one,map_one,map_one],?_⟩
    intro i hi l _ y hy
    have hv : y = 1 := by rw [← ds hi y,← hy,hz,map_one]
    rw [hv,map_one,map_one]
  by_cases ht : ∃ i ≤ n, ∃ l, k = rep i l ∧ ∃ y, x = s i y
  · obtain ⟨i,hi,l,rfl,y,rfl⟩ := ht
    exact ⟨s i (a l y),hl _,hr _,fun h => False.elim (hz h),fun _ hj =>
      deg_face ha hi hj _ _,fun _ hj _ hk _ hy => agree ha hi hj hk hy⟩
  obtain ⟨z,hz'⟩ := faces ha k x
  exact ⟨z,hl _,hr _,fun h => False.elim (hz h),hz',fun i hi l hk y hy =>
    False.elim (ht ⟨i,hi,l,hk,y,hy⟩)⟩

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## A relative comparison theorem for free simplicial resolutions
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


theorem advance (ha : Prior C a) (he : Ends C a) :
    ∃ b : Row S Y (n+1), Next a b ∧ Ends C b := by
  choose v hv using prescribe ha he
  let b : Row S Y (n+1) := fun k =>
    FreeGroup.lift fun j : S.Letters (n+1) => v k (S.letter j.val)
  have hl (k) (x : S.obj (n+2)) : b k (S.letter x) = v k (S.letter x) :=
    S.lift_apply (fun x => v k (S.letter x)) (by
      intro y
      exact (hv _ _).erase (S.erase y)) x
  have hd (i : ℕ) (hi : i ≤ n+1) (k) : (d i).comp (b k) = (a (cut i k)).comp (d i) := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,← S.letter_of,hl]
    exact (hv _ _).face _ hi
  have hs (i : ℕ) (hi : i ≤ n) (k) : (b (rep i k)).comp (s i) = (s i).comp (a k) := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,← S.letter_of,S.s_letter hi,hl,← S.s_letter hi]
    exact (hv _ _).degen _ hi k rfl _ rfl
  refine ⟨b,⟨fun i hi k => DFunLike.congr_fun (hd i hi k),
    fun i hi k => DFunLike.congr_fun (hs i hi k)⟩,?_,?_⟩
  · intro h
    apply FreeGroup.ext_hom
    intro j
    rw [← S.letter_of,hl]
    exact (hv _ _).left h rfl
  intro h k hk
  apply FreeGroup.ext_hom
  intro j
  rw [← S.letter_of,hl]
  exact (hv _ _).right h hk

structure Cylinder (C : Data S Y) where
  row (i : ℕ) : Row S Y i
  next (i : ℕ) : Next (row i) (row (i+1))
  ends (i : ℕ) : Ends C (row i)
  first : Prior C (row 0)

theorem cylinder (C : Data S Y) : Nonempty (Cylinder C) := by
  let A (i : ℕ) := {u : Row S Y i // Ends C u ∧ Prior C u}
  obtain ⟨t,ht,ht'⟩ := start C
  have hw (i : ℕ) (a : A i) : ∃ b : A (i+1), Next a.val b.val := by
    obtain ⟨b,hb,hb'⟩ := advance a.property.2 a.property.1
    exact ⟨⟨b,hb',⟨a.val,hb⟩⟩,hb⟩
  choose u hu using hw
  let z (i : ℕ) := Nat.rec (motive := A) (⟨t,ht,ht'⟩ : A 0) u i
  exact ⟨⟨fun i => (z i).val,fun i => hu i (z i),fun i => (z i).property.1,ht'⟩⟩

end Parafree.Pro.Homology.Revised.Vogel.Compare

end
