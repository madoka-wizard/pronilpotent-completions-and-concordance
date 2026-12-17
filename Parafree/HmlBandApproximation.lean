module

public import Parafree.HmlLemmaThree
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Signed heights on all cosets of the finite index subgroup
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable (R : Prepared L A)


def idx (g : G) : G ⧸ T.H m := (Independent.unique_index R.r R.reps g).choose

theorem idx_mem (g : G) : g * (R.r (idx R g))⁻¹ ∈ T.H m :=
  (Independent.unique_index R.r R.reps g).choose_spec.1

theorem idx_eq (g : G) (i : G ⧸ T.H m) (h : g * (R.r i)⁻¹ ∈ T.H m) :
    idx R g = i := ((Independent.unique_index R.r R.reps g).choose_spec.2 i h).symm

def height (s : Bool) (g : G) : ℤ := (L.w s).val (g*(R.r (idx R g))⁻¹)

theorem signs (g : G) : height R true g = -height R false g := rfl

theorem value (u : G) (hu : u ∈ T.H m) (i : G ⧸ T.H m) (s : Bool) :
    height R s (u * R.r i) = (L.w s).val u := by
  rw [height,idx_eq R _ i (by rwa [mul_inv_cancel_right]),mul_inv_cancel_right]

theorem left (hu : t ∈ T.H m) (s : Bool) (g : G) :
    height R s (t*g) = (L.w s).val t + height R s g := by
  have hh := (T.H m).mul_mem hu (idx_mem R g)
  rw [height,idx_eq R _ (idx R g) (by rwa [mul_assoc]),mul_assoc,
    (L.w s).mul _ hu _ (idx_mem R g)]
  rfl

theorem kernel_left (ht : t ∈ L.W.kernel) (s : Bool) (g : G) :
    height R s (t*g) = height R s g := by
  rw [left R ht.1]
  cases s <;> simp [Window.w,Weight.signed,ht.2]

theorem same (h : g * t⁻¹ ∈ T.N m) (s : Bool) : height R s g = height R s t := by
  simpa only [inv_mul_cancel_right] using kernel_left R (L.W.le_kernel h) s t

theorem shift (s : Bool) (g t : G) :
    height R s (g*t) = height R s g + height R s (R.r (idx R g)*t) := by
  have hh := left R (idx_mem R g) s (R.r (idx R g)*t)
  rw [← mul_assoc,inv_mul_cancel_right] at hh
  exact hh

theorem travel (t : G) :
    ∃ b : ℤ, ∀ s g, height R s (g*t) ≤ height R s g + b := by
  classical
  let _ := Fintype.ofFinite (G ⧸ T.H m)
  let d (i : Bool × (G ⧸ T.H m)) := height R i.1 (R.r i.2*t)
  obtain ⟨b,hb⟩ := (Finset.univ.image d).exists_le
  refine ⟨b,fun s g => ?_⟩
  rw [shift]
  exact add_le_add_right (hb _ (Finset.mem_image_of_mem d (Finset.mem_univ (s,idx R g)))) _

end Parafree.Pro.Band

end

/-!
## Simultaneous vanishing near the two ends
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable (R : Prepared L A)


theorem group_ring_induction (hp : p.Prime) (Q : GroupRing G p → Prop) (hz : Q 0)
    (hr : ∀ g, Q (regular G p g)) (ha : ∀ a b, Q a → Q b → Q (a+b))
    (y : GroupRing G p) : Q y := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact hz
  | add _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | single g a =>
    have he : MonoidAlgebra.single g a = (a.val : GroupRing G p) * regular G p g := by
      rw [MonoidAlgebra.natCast_def,MonoidAlgebra.of_apply,MonoidAlgebra.single_mul_single,
        ZMod.natCast_zmod_val,one_mul,mul_one]
    rw [he,← nsmul_eq_mul]
    induction a.val with
    | zero => simpa only [zero_smul] using hz
    | succ n ih => rw [succ_nsmul]; exact ha _ _ ih (hr g)

theorem terms (M : Model G p) (hp : p.Prime) (x : GroupRing G p) :
    Terms M.act (⊤ : Subgroup G) (M.ρ x) := by
  induction x using group_ring_induction hp with
  | hz => rw [map_zero];exact .zero
  | hr g =>
    change Terms M.act _ (M.act g)
    simpa using Terms.term (σ := M.act) 1 (Subgroup.mem_top g)
  | ha a b h k => rw [map_add]; exact h.add k

def Vanish (b : ℤ) (x : M.D) : Prop :=
  x ∈ hull M.act ⊤ ∧ ∀ (s : Bool) (g : G), height R s g < -b → S.part s m g x = 0

variable {R}

theorem Vanish.mono (h : Vanish R a x) (hb : a ≤ b) : Vanish R b x :=
  ⟨h.1,fun s g hg => h.2 s g (by omega)⟩

theorem Vanish.zero : Vanish R b 0 :=
  ⟨zero_mem _,fun s g _ => S.part_zero s m g⟩

theorem Vanish.add (h : Vanish R b x) (k : Vanish R b y) : Vanish R b (x+y) :=
  ⟨add_mem h.1 k.1,fun s g hg => by rw [S.part_add s m g h.1 k.1,h.2 s g hg,k.2 s g hg,zero_add]⟩

theorem Vanish.sub (h : Vanish R b x) (k : Vanish R b y) : Vanish R b (x-y) :=
  ⟨sub_mem h.1 k.1,fun s g hg => by rw [S.part_sub s m g h.1 k.1,h.2 s g hg,k.2 s g hg,sub_zero]⟩

theorem Vanish.kernel (h : Vanish R b x) (ht : t ∈ L.W.kernel) : Vanish R b (M.act t*x) := by
  refine ⟨mul_mem (System.act_all _ _) h.1,fun s g hg => ?_⟩
  rw [S.part_left s g ht.1 h.1,h.2 _ _ (by rw [kernel_left R (L.W.kernel.inv_mem ht)];exact hg),
    mul_zero]

theorem Vanish.linear (h : Vanish R b x) (r : GroupRing L.W.char.ker p) :
    Vanish R b (M.ρ (coeffMap (ZMod p) (kernelInclusion L.W.char) r)*x) := by
  induction r using group_ring_induction S.prime with
  | hz => rw [map_zero,map_zero,zero_mul];exact .zero
  | hr g =>
    rw [show coeffMap (ZMod p) (kernelInclusion L.W.char) (regular _ _ g) =
      regular G p (kernelInclusion L.W.char g) from coeffMap_vec _ _ _]
    exact h.kernel (Prepared.mem_kernel g)
  | ha a b h₁ h₂ => rw [map_add,map_add,add_mul]; exact h₁.add h₂

end Parafree.Pro.Band

end

/-!
## Bounds uniform in a finite family and under multiplication on the right
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable (R : Prepared L A)


theorem common {ι : Type*} [Finite ι] {Q : ι → ℤ → Prop}
    (mono : ∀ i c d, c ≤ d → Q i c → Q i d) (ex : ∀ i, ∃ c, Q i c) :
    ∃ c : ℤ, ∀ i, Q i c := by
  classical
  choose b hb using ex
  let _ := Fintype.ofFinite ι
  obtain ⟨c,hc⟩ := (Finset.univ.image b).exists_le
  exact ⟨c,fun i => mono i _ c (hc _ (Finset.mem_image_of_mem b (Finset.mem_univ _))) (hb i)⟩

theorem right (r : GroupRing G p) : ∃ b : ℤ, ∀ x, Vanish R 0 x → Vanish R b (x*M.ρ r) := by
  induction r using group_ring_induction S.prime with
  | hz => exact ⟨0,fun _ _ => by rw [map_zero,mul_zero];exact .zero⟩
  | hr t =>
    obtain ⟨b,hb⟩ := travel R t⁻¹
    refine ⟨b,fun x hx => ⟨mul_mem hx.1 (System.act_all _ t),fun s g hg => ?_⟩⟩
    change S.part s m g (x * M.act t) = 0
    rw [S.part_right,hx.2 s _ (by have := hb s g; omega),zero_mul]
  | ha r t h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    refine ⟨max a b,fun x hx => ?_⟩
    rw [map_add,mul_add]
    exact ((ha x hx).mono (le_max_left _ _)).add ((hb x hx).mono (le_max_right _ _))

def Admissible (x : M.D) : Prop :=
  x ∈ S.ring 0 m ∧ ∀ t, L.Ready (x*M.act (R.r t)⁻¹)

variable {R}

theorem Admissible.global (h : Admissible R x) : x ∈ hull M.act ⊤ :=
  hull_mono le_top (S.ring_le 0 m h.1)

theorem Admissible.zero : Admissible R 0 :=
  ⟨zero_mem _,fun t => by rw [zero_mul]; exact ⟨zero_mem _,by rw [zero_mul];exact .zero⟩⟩

theorem Admissible.add (h : Admissible R x) (k : Admissible R y) : Admissible R (x+y) :=
  ⟨add_mem h.1 k.1,fun t => by rw [add_mul]; exact (h.2 t).add (k.2 t)⟩

theorem Admissible.scale (h : Admissible R x) (r : GroupRing G p) : Admissible R (M.ρ r*x) := by
  induction r using group_ring_induction S.prime with
  | hz => rw [map_zero,zero_mul];exact .zero
  | hr g =>
    change Admissible R (M.act g * x)
    refine ⟨mul_mem (S.ring_act m (by rw [T.start]; exact Subgroup.mem_top g)) h.1,fun t => ?_⟩
    rw [mul_assoc]
    exact (h.2 t).left g
  | ha r t h k => rw [map_add,add_mul]; exact h.add k

theorem Admissible.bounded (h : Admissible R x) : ∃ c, Vanish R c x := by
  have hh (i : Bool × (G ⧸ T.H m)) : ∃ c : ℤ, ∀ g ∈ T.H m,
      (L.w i.1).val g < -c → S.part i.1 m g (x*M.act (R.r i.2)⁻¹) = 0 := by
    obtain ⟨u,hu,hu'⟩ := L.bottom i.1
    obtain ⟨d,hd⟩ := L.lower i.1 (h.2 i.2) (t := u) ⟨hu,hu'⟩
    exact ⟨-d,fun g hg hlt => Classical.byContradiction fun hn =>
      (not_lt.mpr (hd _ hg hn)) (by omega)⟩
  obtain ⟨c,hc⟩ := common (fun i a b hab ha g hg hlt => ha g hg (by omega)) hh
  refine ⟨c,h.global,fun s g hg => ?_⟩
  have he := hc (s,idx R g) _ (idx_mem R g) hg
  dsimp only at he
  rw [S.part_right,inv_inv,inv_mul_cancel_right,mul_eq_zero] at he
  exact he.resolve_right (act_ne_zero _ _)

end Parafree.Pro.Band

end

/-!
## Integral approximation with simultaneous control of both ends
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable (R : Prepared L A)


variable {R}

theorem Admissible.few (h : Admissible R x) (s : Bool) :
    Few (T.N m) {g | height R s g < 0 ∧ S.part s m g x ≠ 0} := by
  let C (i : G ⧸ T.H m) := (fun u => u*R.r i) '' L.slice s (x*M.act (R.r i)⁻¹) 0
  have hc : Few (T.N m) (⋃ i, C i) := by
    unfold Few
    rw [Set.image_iUnion]
    exact Set.finite_iUnion (fun i => (L.finite_slice s (h.2 i) 0).right (R.r i))
  refine hc.subset ?_
  rintro g ⟨hl,hn⟩
  let i := idx R g
  refine Set.mem_iUnion.mpr ⟨i,g*(R.r i)⁻¹,⟨idx_mem R g,?_,hl.le⟩,inv_mul_cancel_right _ _⟩
  rw [S.part_right,inv_inv,inv_mul_cancel_right]
  exact mul_ne_zero hn (act_ne_zero _ _)

theorem Admissible.half (h : Admissible R x) (s : Bool) :
    ∃ z : GroupRing G p, ∀ (r : Bool) (g : G), S.part r m g (M.ρ z) =
      if height R s g < 0 then S.part s m g x else 0 := by
  classical
  obtain ⟨F,hF,hd,hc⟩ := (h.few s).reps
  have hu : (∑ t ∈ F, S.part s m t x) ∈ M.ρ.range := by
    refine sum_mem fun g _ => ?_
    obtain ⟨v,hv⟩ := S.part_integral s le_top (Subgroup.mem_top g) h.1
    exact ⟨push p (⊤ : Subgroup G).subtype v,hv⟩
  obtain ⟨z,hz⟩ := hu
  refine ⟨z,fun r g => ?_⟩
  rw [hz]
  by_cases hh : ∃ t ∈ F, g*t⁻¹ ∈ T.N m
  · obtain ⟨t,ht,he⟩ := hh
    have hg : height R s g < 0 := (same R he s).trans_lt (hF ht).1
    rw [if_pos hg]
    exact S.sum_hit r s hd h.global _ ⟨_,ht,he⟩
  rw [S.sum_miss r s h.global _ hh]
  split
  · rename_i hlt
    exact (Classical.byContradiction fun hn => hh (hc _ ⟨hlt,hn⟩)).symm
  rfl

theorem Admissible.approximate (h : Admissible R x) :
    ∃ z : GroupRing G p, Vanish R 0 (x - M.ρ z) := by
  obtain ⟨u,hu⟩ := h.half false
  obtain ⟨v,hv⟩ := h.half true
  have h₁ := (terms M S.prime u).mem_hull (Set.Subset.refl _)
  have h₂ := (terms M S.prime v).mem_hull (Set.Subset.refl _)
  refine ⟨u+v,?_⟩
  rw [map_add]
  refine ⟨sub_mem h.global (add_mem h₁ h₂),fun s g hg => ?_⟩
  rw [S.part_sub s m g h.global (add_mem h₁ h₂),S.part_add s m g h₁ h₂,hu,hv,signs]
  cases s with
  | false => rw [if_pos (by omega),if_neg (by omega),add_zero,sub_self]
  | true =>
    rw [signs] at hg
    rw [if_neg (by omega),if_pos (by omega),zero_add,sub_self]

end Parafree.Pro.Band

end
