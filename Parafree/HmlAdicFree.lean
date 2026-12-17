module

public import Parafree.HmlAdicTests
public import Parafree.HmlProPFree
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Free pro-p groups on a basis converging to the identity
-/

noncomputable section

namespace Parafree.Adic.Limit

universe u v

open Pro.Homology.ProP (Term term_finite)

variable {α : Type u} {p : ℕ} {R : Type v} [Group R]

open scoped Classical

abbrev Stage (α : Type u) := Finset α × ℕ
abbrev Piece (p : ℕ) (i : Stage α) := Term (↥i.1) p i.2

def erase (s : Finset α) : FreeGroup α →* FreeGroup (↥s) :=
  FreeGroup.lift fun a => if h : a ∈ s then FreeGroup.of ⟨a,h⟩ else 1

def includeWord (s : Finset α) : FreeGroup ↥s →* FreeGroup α :=
  FreeGroup.lift fun a => FreeGroup.of a.val

theorem erase_include (s : Finset α) (w : FreeGroup ↥s) :
    erase s (includeWord s w) = w := by
  have he : (erase s).comp (includeWord s) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp [includeWord,erase,a.property]
  exact DFunLike.congr_fun he w

theorem erase_small {s t : Finset α} (h : s ⊆ t) (w : FreeGroup α) :
    erase s (includeWord t (erase t w)) = erase s w := by
  have he : (erase s).comp ((includeWord t).comp (erase t)) = erase s := by
    apply FreeGroup.ext_hom
    intro a
    by_cases ha : a ∈ t
    · simp [erase,includeWord,ha]
    · have h' : a ∉ s := fun e => ha (h e)
      simp [erase,ha,h']
  exact DFunLike.congr_fun he w

def project (p : ℕ) (i : Stage α) : FreeGroup α →* Piece p i :=
  (QuotientGroup.mk' _).comp (erase i.1)

theorem project_include (p : ℕ) (i : Stage α) (w : FreeGroup ↥i.1) :
    project p i (includeWord i.1 w) = QuotientGroup.mk' _ w := by
  rw [project,MonoidHom.comp_apply,erase_include]

theorem project_surjective (p : ℕ) (i : Stage α) :
    Function.Surjective (project p i) := by
  intro x
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact ⟨_,project_include p i w⟩

theorem project_anti (p : ℕ) {i j : Stage α} (h : i ≤ j) :
    (project p j).ker ≤ (project p i).ker := by
  intro w hw
  change QuotientGroup.mk' _ (erase j.1 w) = 1 at hw
  change QuotientGroup.mk' _ (erase i.1 w) = 1
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← erase_small h.1 w]
  exact pSeries_antitone _ p h.2 (pSeries_functorial p
    ((erase i.1).comp (includeWord j.1)) _ ((QuotientGroup.eq_one_iff _).mp hw))

end Parafree.Adic.Limit

end

/-!
## Compatible families of finite p-group coordinates
-/

noncomputable section

namespace Parafree.Adic.Limit

universe u v

open Pro.Homology.ProP (Term term_finite)

variable {α : Type u} {p : ℕ} {R : Type v} [Group R]

open scoped Classical

/-- Compatibility in the inverse limit, using simultaneous representatives.
Every two stages have a common refinement and the projections are onto. -/
def points (α : Type u) (p : ℕ) : Subgroup ((i : Stage α) → Piece p i) where
  carrier := {x | ∀ i j, ∃ w : FreeGroup α, project p i w = x i ∧ project p j w = x j}
  one_mem' := fun i j => ⟨1,map_one _,map_one _⟩
  mul_mem' {x y} hx hy i j := by
    obtain ⟨a,ha,ha'⟩ := hx i j
    obtain ⟨b,hb,hb'⟩ := hy i j
    exact ⟨a*b,(map_mul _ _ _).trans (congrArg₂ (· * ·) ha hb),
      (map_mul _ _ _).trans (congrArg₂ (· * ·) ha' hb')⟩
  inv_mem' {x} hx i j := by
    obtain ⟨a,ha,ha'⟩ := hx i j
    exact ⟨a⁻¹,(map_inv _ _).trans (congrArg Inv.inv ha),
      (map_inv _ _).trans (congrArg Inv.inv ha')⟩

abbrev Free (α : Type u) (p : ℕ) := ↥(points α p)

def atStage (p : ℕ) (i : Stage α) : Free α p →* Piece p i where
  toFun x := x.val i
  map_mul' _ _ := rfl
  map_one' := rfl

def incl (α : Type u) (p : ℕ) : FreeGroup α →* Free α p where
  toFun w := ⟨fun i => project p i w,fun _ _ => ⟨w,rfl,rfl⟩⟩
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_one' := Subtype.ext (funext fun _ => map_one _)

theorem at_incl (i : Stage α) (w : FreeGroup α) :
    atStage p i (incl α p w) = project p i w := rfl

theorem down (x : Free α p) {i j : Stage α} (h : i ≤ j) {w : FreeGroup α}
    (hw : project p j w = atStage p j x) : project p i w = atStage p i x := by
  obtain ⟨a,ha,hb⟩ := x.property i j
  exact (Pro.eq_on_fibers (project_anti p h) (hw.trans hb.symm)).trans ha

theorem at_anti (p : ℕ) {i j : Stage α} (h : i ≤ j) :
    (atStage p j).ker ≤ (atStage p i).ker := by
  intro x hx
  exact (down x h ((map_one (project p j)).trans (MonoidHom.mem_ker.mp hx).symm)).symm.trans
    (map_one _)

theorem approx (x : Free α p) (j : Stage α) :
    ∃ w : FreeGroup α, ∀ i ≤ j, atStage p i (incl α p w) = atStage p i x := by
  obtain ⟨w,hw⟩ := project_surjective p j (atStage p j x)
  exact ⟨w,fun i hi => down x hi hw⟩

instance : Tests (Free α p) where
  valid q := ∃ i : Stage α, (atStage p i).ker ≤ q.ker
  trivial := ⟨(∅,0),fun _ _ => rfl⟩
  prod := by
    intro Q R hQ hR a b ha hb
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨i ⊔ j,?_⟩
    rw [MonoidHom.ker_prod]
    exact le_inf ((at_anti _ le_sup_left).trans hi) ((at_anti _ le_sup_right).trans hj)

theorem valid (i : Stage α) : Tests.valid (atStage p i) := ⟨i,le_rfl⟩

end Parafree.Adic.Limit

end

/-!
## Separation, finite lifting and the free pro-p universal property
-/

noncomputable section

namespace Parafree.Adic.Limit

universe u v

open Pro.Homology.ProP (Term term_finite)

variable {α : Type u} {p : ℕ} {R : Type v} [Group R]

open scoped Classical

instance : FreeTests p (Free α p) where
  separate := by
    intro hp x hx
    obtain ⟨i,hi⟩ : ∃ i : Stage α, atStage p i x ≠ 1 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨hf,ht⟩ := term_finite (α := ↥i.1) hp i.2
    exact ⟨_,inferInstance,hf,ht,atStage p i,valid i,hi⟩
  refine := by
    intro hp Q hQ hfin q _ hq
    obtain ⟨i,hi⟩ := hq
    let a := (q.comp (incl α p)).comp (includeWord i.1)
    refine ⟨FreeGroup ↥i.1,inferInstance,inferInstance,a,?_⟩
    intro S hS hSf z hz
    obtain ⟨n,hn⟩ := pSeries_le_ker hp hz z
    let b := QuotientGroup.lift _ z hn
    let j : Stage α := (i.1,n)
    let w := b.comp (atStage p j)
    refine ⟨w,⟨j,fun x hx => MonoidHom.mem_ker.mpr
      (by change b (atStage p j x) = 1; rw [MonoidHom.mem_ker.mp hx,map_one])⟩,fun x => ?_⟩
    obtain ⟨v,hv,hv'⟩ := x.property i j
    refine ⟨erase i.1 v,Pro.eq_on_fibers hi ?_,congrArg b hv'⟩
    rw [at_incl,project_include]
    exact hv

/-- Continuity on a finite target is equivalently factorization through a stage. -/
def Continuous (q : Free α p →* R) : Prop :=
  ∃ i : Stage α, (atStage p i).ker ≤ q.ker

def gen (α : Type u) (p : ℕ) (a : α) : Free α p := incl α p (FreeGroup.of a)

theorem tends {q : Free α p →* R} (hq : Continuous q) :
    {a : α | q (gen α p a) ≠ 1}.Finite := by
  obtain ⟨i,hi⟩ := hq
  refine i.1.finite_toSet.subset ?_
  intro a ha
  by_contra hn
  apply ha
  apply MonoidHom.mem_ker.mp
  apply hi
  rw [MonoidHom.mem_ker,gen,at_incl,project,MonoidHom.comp_apply]
  have h : a ∉ i.1 := hn
  simp [erase,h]

theorem unique {q r : Free α p →* R} (hq : Continuous q) (hr : Continuous r)
    (h : ∀ a, q (gen α p a) = r (gen α p a)) : q = r := by
  have he : q.comp (incl α p) = r.comp (incl α p) := FreeGroup.ext_hom _ _ h
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hr
  apply MonoidHom.ext
  intro x
  obtain ⟨w,hw⟩ := approx x (i ⊔ j)
  exact (Pro.eq_on_fibers hi (hw i le_sup_left)).symm.trans
    ((DFunLike.congr_fun he w).trans (Pro.eq_on_fibers hj (hw j le_sup_right)))

theorem universal [Finite R] (hp : p.Prime) (hr : IsPGroup p R)
    (f : α → R) (hf : {a | f a ≠ 1}.Finite) :
    ∃! q : Free α p →* R, Continuous q ∧ ∀ a, q (gen α p a) = f a := by
  let s := hf.toFinset
  let t : FreeGroup ↥s →* R := FreeGroup.lift fun a => f a.val
  obtain ⟨n,hn⟩ := pSeries_le_ker hp hr t
  let b := QuotientGroup.lift _ t hn
  let i : Stage α := (s,n)
  let q := b.comp (atStage p i)
  have hc : Continuous q := ⟨i,fun x hx => MonoidHom.mem_ker.mpr
    (by change b (atStage p i x) = 1; rw [MonoidHom.mem_ker.mp hx,map_one])⟩
  have he (a : α) : q (gen α p a) = f a := by
    change t (erase s (FreeGroup.of a)) = f a
    by_cases ha : a ∈ s
    · simp [t,erase,ha]
    · have h : f a = 1 := by
        by_contra hh
        exact ha (hf.mem_toFinset.mpr hh)
      simp [erase,ha,h]
  exact ⟨q,⟨hc,he⟩,fun r h => unique h.1 hc (fun a => (h.2 a).trans (he a).symm)⟩

end Parafree.Adic.Limit

end
