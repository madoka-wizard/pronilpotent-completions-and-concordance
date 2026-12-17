module

public import Parafree.HmlVogelCylinder
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Generation by faces and degeneracies for the ordinal convention on naturals
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


variable {m : ℕ} {f : ℕ → ℕ}

theorem bijective_order (h : Valid m n f)
    (hi : ¬∃ i < m, f i = f (i+1)) (hs : ¬∃ j ≤ n, ∀ i ≤ m, f i ≠ j) :
    m = n ∧ ∀ i ≤ m, f i = i := by
  push Not at hs
  have he (i : ℕ) (k : i ≤ m) : f i = i := by
    induction i with
    | zero =>
      obtain ⟨j,_,hj⟩ := hs 0 (Nat.zero_le _)
      exact Nat.eq_zero_of_le_zero ((h.1 (Nat.zero_le j)).trans hj.le)
    | succ i ih =>
      have hh := ih (by omega)
      have hl : f i ≤ f (i+1) := h.1 (Nat.le_succ i)
      have hn : f i ≠ f (i+1) := fun e => hi ⟨_,k,e⟩
      have hv : f (i+1) ≤ n := h.le k
      change f (i+1) = i+1
      obtain ⟨j,hj,hj'⟩ := hs (i+1) (by omega)
      rcases le_or_gt j i with a|a
      · have := h.1 a
        omega
      have := h.1 (show i+1 ≤ j from a)
      omega
  obtain ⟨j,hj,hj'⟩ := hs n le_rfl
  have hl := h.2
  rw [he _ hj] at hj'
  rw [he _ le_rfl] at hl
  exact ⟨by omega,he⟩

theorem collapse {i : ℕ} (h : f i = f (i+1)) (j : ℕ) :
    ((f ∘ skip i) ∘ dup i) j = f j := by
  simp only [Function.comp_apply,skip,dup]
  split_ifs <;> try exact congrArg f (by omega)
  have e : j = i := by omega
  subst j
  exact h.symm

theorem omit_index {j : ℕ} (h : ∀ i ≤ m, f i ≠ j) (i : ℕ) (hi : i ≤ m) :
    (skip j ∘ (dup (j-1) ∘ f)) i = f i := by
  have := h i hi
  simp only [Function.comp_apply,skip,dup]
  split_ifs <;> omega

variable {X : ℕ → Type} [∀ i, Group (X i)] [Simplicial X]
  (w : ∀ i, X i →* Y i)
  (hd : ∀ n i, i ≤ n+1 → ∀ x, w n (d i x) = d i (w (n+1) x))
  (hs : ∀ n i, i ≤ n → ∀ x, w (n+1) (s i x) = s i (w n x))

include hd hs in
theorem natural (h : Valid m n f) (x : X n) :
    w m (res m f x) = res m f (w n x) := by
  induction l : m+n using Nat.strong_induction_on generalizing m n f with
  | h l ih =>
  by_cases hd' : ∃ i < m, f i = f (i+1)
  · obtain ⟨i,hi,he⟩ := hd'
    cases m with
    | zero => omega
    | succ m =>
      have hv := h.comp (skip_valid m i)
      have hu (Z : ℕ → Type) [∀ i, Group (Z i)] [Simplicial Z] (z : Z n) :
          res (m+1) f z = s i (res m (f ∘ skip i) z) := by
        unfold s
        rw [res_comp hv (dup_valid (by omega))]
        exact (res_eq (fun j _ => collapse he j) z).symm
      rw [hu X,hu Y,hs _ _ (by omega),ih _ (by omega) hv _ rfl]
  by_cases hs' : ∃ j ≤ n, ∀ i ≤ m, f i ≠ j
  · obtain ⟨j,hj,he⟩ := hs'
    cases n with
    | zero => exact (he 0 (Nat.zero_le _) ((h.le (Nat.zero_le _)).antisymm
        (Nat.zero_le _) |>.trans (by omega))).elim
    | succ n =>
      have hv := (dup_valid (show j-1 ≤ n by omega)).comp h
      have hu (Z : ℕ → Type) [∀ i, Group (Z i)] [Simplicial Z] (z : Z (n+1)) :
          res m f z = res m (dup (j-1) ∘ f) (d j z) := by
        unfold d
        rw [res_comp (skip_valid _ _) hv]
        exact (res_eq (omit_index he) z).symm
      rw [hu X,hu Y,ih _ (by omega) hv _ rfl,hd _ _ hj]
  obtain ⟨rfl,he⟩ := bijective_order h hd' hs'
  rw [res_id he,res_id he]


end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## Realization of any homomorphism of components
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


def Cylinder.map (L : Cylinder C) : Morph S.Loops Y where
  map i := L.row i 0
  natural {_ _ _} h x := natural (fun i => L.row i 0)
    (fun n i hi y => ((L.next n).face i hi 0 y).symm)
    (fun n i hi y => (L.next n).degen i hi 0 y) h x

theorem Cylinder.induces (L : Cylinder C) : πmap L.map = C.aim := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (B S.Loops 0) x
  exact L.first 0 y

def trivial (S : Shape) (Y : ℕ → Type) [∀ i, Group (Y i)] [Simplicial Y] :
    Morph S.Loops Y where
  map _ := 1
  natural _ _ := (map_one _).symm

theorem realize (r : π S.Loops →* π Y) (h : ∀ i, Subsingleton (Pi Y (i+1))) :
    ∃ v : Morph S.Loops Y, πmap v = r := by
  let C : Data S Y := ⟨r,False,trivial S Y,trivial S Y,False.elim,False.elim,h⟩
  obtain ⟨L⟩ := cylinder C
  exact ⟨L.map,L.induces⟩

def interpolation (f g : Morph S.Loops Y) (he : πmap f = πmap g)
    (h : ∀ i, Subsingleton (Pi Y (i+1))) : Data S Y :=
  ⟨πmap f,True,g,f,fun _ => he.symm,fun _ => rfl,h⟩

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## An actual simplicial homotopy in the category of groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


open _root_.Simplicial CategoryTheory

namespace Cylinder

variable (b : Cylinder C)

def slide (n j : ℕ) : S.Loops n →* Y (n+1) := (b.row (n+1) (j+1)).comp (s j)

theorem start (h : C.fixed) (x : S.Loops n) : d 0 (b.slide n 0 x) = C.left.map n x := by
  rw [slide,MonoidHom.comp_apply,(b.next n).face _ (by omega),ds (Nat.zero_le _),
    show cut 0 1 = 0 from rfl,(b.ends n).left h]

theorem finish (h : C.fixed) (x : S.Loops n) : d (n+1) (b.slide n n x) = C.right.map n x := by
  rw [slide,MonoidHom.comp_apply,(b.next n).face _ le_rfl,ds' le_rfl,
    show cut (n+1) (n+1) = n+1 by simp [cut],(b.ends n).right h _ (by omega)]

theorem slide_left {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : S.Loops (n+1)) :
    d i (b.slide (n+1) (j+1) x) = b.slide n j (d i x) := by
  rw [slide,MonoidHom.comp_apply,(b.next _).face _ (by omega),ds_lt h hj,
    show cut i (j+2) = j+1 by unfold cut; split <;> omega]
  rfl

theorem middle {j : ℕ} (hj : j ≤ n) (x : S.Loops (n+1)) :
    d (j+1) (b.slide (n+1) (j+1) x) = d (j+1) (b.slide (n+1) j x) := by
  simp only [slide,MonoidHom.comp_apply,(b.next (n+1)).face _ (show j+1 ≤ n+2 by omega),
    ds (Nat.succ_le_succ hj),ds' (hj.trans (Nat.le_succ n))]
  simp [cut]

theorem slide_right {i j : ℕ} (h : j < i) (hi : i ≤ n+1) (x : S.Loops (n+1)) :
    d (i+1) (b.slide (n+1) j x) = b.slide n j (d i x) := by
  rw [slide,MonoidHom.comp_apply,(b.next _).face _ (by omega),ds_gt h (by omega),
    show cut (i+1) (j+1) = j+1 by unfold cut; split <;> omega]
  rfl

theorem lower {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (x : S.Loops n) :
    s i (b.slide n j x) = b.slide (n+1) (j+1) (s i x) := by
  rw [slide,MonoidHom.comp_apply,← (b.next _).degen _ (by omega),ss h hj,
    show rep i (j+1) = j+2 by unfold rep; split <;> omega]
  rfl

theorem upper {i j : ℕ} (h : j ≤ i) (hi : i ≤ n) (x : S.Loops n) :
    s (i+1) (b.slide n j x) = b.slide (n+1) j (s i x) := by
  rw [slide,MonoidHom.comp_apply,← (b.next _).degen _ (by omega),← ss h hi,
    show rep (i+1) (j+1) = j+1 by unfold rep; split <;> omega]
  rfl

def homotopy (b : Cylinder C) (h : C.fixed) :
    SimplicialObject.Homotopy C.right.asNat C.left.asNat where
  h {n} i := GrpCat.ofHom (b.slide n i.val)
  h_zero_comp_δ_zero n := by
    rw [delta]
    exact GrpCat.ext fun x => b.start h x
  h_last_comp_δ_last n := by
    rw [delta]
    exact GrpCat.ext fun x => b.finish h x
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    rw [delta,delta]
    exact GrpCat.ext fun x => b.slide_left (i := i.val) (j := j.val) hij
      (Nat.le_of_lt_succ j.isLt) x
  h_succ_comp_δ_castSucc_succ j := by
    rw [delta]
    exact GrpCat.ext fun x => b.middle (Nat.le_of_lt_succ j.isLt) x
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    rw [delta,delta]
    exact GrpCat.ext fun x => b.slide_right (j := j.val) (i := i.val) hji
      (Nat.le_of_lt_succ i.isLt) x
  h_comp_σ_castSucc_of_le i j hij := by
    rw [sigma,sigma]
    exact GrpCat.ext fun x => b.lower (i := i.val) (j := j.val) hij
      (Nat.le_of_lt_succ j.isLt) x
  h_comp_σ_succ_of_lt i j hji := by
    rw [sigma,sigma]
    exact GrpCat.ext fun x => b.upper (i := i.val) (j := j.val) hji
      (Nat.le_of_lt_succ i.isLt) x


end Cylinder

theorem homotopic (f g : Morph S.Loops Y) (he : πmap f = πmap g)
    (h : ∀ i, Subsingleton (Pi Y (i+1))) :
    Nonempty (SimplicialObject.Homotopy f.asNat g.asNat) := by
  obtain ⟨L⟩ := cylinder (interpolation f g he h)
  exact ⟨L.homotopy True.intro⟩

end Parafree.Pro.Homology.Revised.Vogel.Compare

end

/-!
## The two inverse homotopies of the comparison map
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Compare

open Kan

variable {S T : Shape} {Y : ℕ → Type} [∀ i, Group (Y i)] [Simplicial Y] {n : ℕ}
variable {C : Data S Y} {a : Row S Y n}


open _root_.Simplicial CategoryTheory

theorem id_pi (S : Shape) : πmap (Morph.ident S.Loops) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (B S.Loops 0) x
  rfl

def Equivalence (p : Morph S.Loops T.Loops) : Prop :=
  ∃ r : Morph T.Loops S.Loops,
    Nonempty (SimplicialObject.Homotopy (p.asNat ≫ r.asNat) (𝟙 (toGrp S.Loops))) ∧
    Nonempty (SimplicialObject.Homotopy (r.asNat ≫ p.asNat) (𝟙 (toGrp T.Loops)))

theorem equivalence {p : Morph S.Loops T.Loops} (hp : Function.Bijective (πmap p))
    (hS : ∀ i, Subsingleton (S.Homotopy (i+1))) (hT : ∀ i, Subsingleton (T.Homotopy (i+1))) :
    Equivalence p := by
  let e := MulEquiv.ofBijective _ hp
  obtain ⟨r,hr⟩ := realize (S := T) (Y := S.Loops) e.symm.toMonoidHom hS
  refine ⟨r,?_,?_⟩
  · apply homotopic (r.comp p) (Morph.ident _) _ hS
    rw [πmap_comp,hr,id_pi]
    exact MonoidHom.ext fun x => e.symm_apply_apply x
  apply homotopic (p.comp r) (Morph.ident _) _ hT
  rw [πmap_comp,hr,id_pi]
  exact MonoidHom.ext fun x => e.apply_symm_apply x

end Parafree.Pro.Homology.Revised.Vogel.Compare

end
