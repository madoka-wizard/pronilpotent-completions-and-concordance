module

public import Parafree.HmlVogelInverse
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Evaluating a simplicial homotopy on a Moore sphere
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan _root_.Simplicial CategoryTheory

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)]
  [Simplicial X] [Simplicial Y] {n : ℕ} {f g : Morph X Y}
  (H : SimplicialObject.Homotopy f.asNat g.asNat)


def prism (i : ℕ) (hi : i ≤ n) : X n →* Y (n+1) :=
  (H.h (n := n) ⟨i,Nat.lt_succ_of_le hi⟩).hom

theorem prism_start (x : X n) : d 0 (prism H 0 (Nat.zero_le n) x) = g.map n x := by
  have he := H.h_zero_comp_δ_zero n
  rw [delta] at he
  exact CategoryTheory.congr_fun he x

theorem prism_finish (x : X n) : d (n+1) (prism H n le_rfl x) = f.map n x := by
  have he := H.h_last_comp_δ_last n
  rw [delta] at he
  exact CategoryTheory.congr_fun he x

theorem prism_meet {j : ℕ} (hj : j < n) (x : X n) :
    d (j+1) (prism H (j+1) hj x) = d (j+1) (prism H j hj.le x) := by
  cases n with
  | zero => omega
  | succ n =>
    have he := H.h_succ_comp_δ_castSucc_succ (n := n) ⟨j,hj⟩
    rw [delta] at he
    exact CategoryTheory.congr_fun he x

theorem prism_lower {i j : ℕ} (h : i < j) (hj : j ≤ n)
    (x : X n) (hx : x ∈ Z X n) : d i (prism H j hj x) = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ j =>
      have he := H.h_succ_comp_δ_castSucc_of_lt (n := n)
        ⟨i,by omega⟩ ⟨j,by omega⟩ (show i ≤ j by omega)
      rw [delta,delta] at he
      have hh : d i (prism H (j+1) hj x) = prism H j (by omega) (d i x) :=
        CategoryTheory.congr_fun he x
      rw [hh,mem_Z.mp hx i (by omega),map_one]

theorem prism_upper {i j : ℕ} (h : j < i) (hi : i ≤ n)
    (x : X n) (hx : x ∈ Z X n) : d (i+1) (prism H j (h.le.trans hi) x) = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have he := H.h_castSucc_comp_δ_succ_of_lt (n := n)
      ⟨i,by omega⟩ ⟨j,by omega⟩ h
    rw [delta,delta] at he
    have hh : d (i+1) (prism H j (by omega) x) = prism H j (by omega) (d i x) :=
      CategoryTheory.congr_fun he x
    rw [hh,mem_Z.mp hx i hi,map_one]

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## Homotopy invariance of all the Moore homotopy groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan _root_.Simplicial CategoryTheory

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)]
  [Simplicial X] [Simplicial Y] {n : ℕ} {f g : Morph X Y}
  (H : SimplicialObject.Homotopy f.asNat g.asNat)


theorem adjacent_faces {i : ℕ} (hi : i ≤ n) {x : Y (n+1)}
    (h : ∀ j ≤ n+1, j ≠ i → j ≠ i+1 → d j x = 1) (hy : d (i+1) x ∈ Z Y n) :
    q (d i x) = q (d (i+1) x) := by
  cases n with
  | zero =>
    rw [show i = 0 by omega]
    exact coequal x
  | succ n => exact adjacent hi h hy

theorem prism_class {i : ℕ} (hi : i ≤ n) {x : X n} (hx : x ∈ Z X n) :
    q (d i (prism H i hi x)) = q (f.map n x) := by

  have he (j) (hj : j ≤ n) (hu : q (d (j+1) (prism H j hj x)) = q (f.map n x)) :
      q (d j (prism H j hj x)) = q (f.map n x) := by
    refine (adjacent_faces hj ?_ (cycles_of_eq hu (f.cycles hx))).trans hu
    intro k hk hk' hk''
    by_cases h : k < j
    · exact prism_lower H h hj x hx
    cases k with
    | zero => omega
    | succ k => exact prism_upper H (by omega : j < k) (by omega) x hx
  refine Nat.decreasingInduction (motive := fun i hi =>
    q (d i (prism H i hi x)) = q (f.map n x)) ?_ (he n le_rfl (by rw [prism_finish])) hi
  intro i hi ih
  apply he
  rw [← prism_meet H hi]
  exact ih

include H in
theorem invariant (n : ℕ) : f.pi n = g.pi n := by
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := cls_surj z
  apply Subtype.ext
  change q (f.map n x.val) = q (g.map n x.val)
  rw [← prism_class H (Nat.zero_le n) x.property,prism_start]

end Parafree.Pro.Homology.Revised.Vogel.Compare

end
