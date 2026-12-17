module

public import Parafree.NilpotentTargets
import Lean.Elab.Tactic.Omega

/-!
# The integral pronilpotent completion as a group of compatible coordinates
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

abbrev Stage (G : Type u) [Group G] (n : ℕ) := G ⧸ lowerCentral G n

abbrev quot (G : Type u) [Group G] (n : ℕ) : G →* Stage G n :=
  QuotientGroup.mk' _

def down (G : Type u) [Group G] {i j : ℕ} (h : i ≤ j) :
    Stage G j →* Stage G i :=
  QuotientGroup.lift (lowerCentral G j) (quot G i) (by
    rw [quot,QuotientGroup.ker_mk']
    exact Subgroup.lowerCentralSeries_antitone ⊤ h)

@[simp] theorem down_quot {i j : ℕ} (h : i ≤ j) (g : G) :
    down G h (quot G j g) = quot G i g := rfl

def compatible (G : Type u) [Group G] : Subgroup ((n : ℕ) → Stage G n) where
  carrier := {x | ∀ i j (h : i ≤ j), down G h (x j) = x i}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' {x y} hx hy i j h := by
    change down G h (x j * y j) = x i * y i
    rw [map_mul,hx _ _ h,hy _ _ h]
  inv_mem' {x} hx i j h := by
    change down G h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv,hx _ _ h]

/-- We use the abstract group of the inverse limit. The group is discrete. -/
abbrev Completion (G : Type u) [Group G] := ↥(compatible G)

def proj (G : Type u) [Group G] (i : ℕ) : Completion G →* Stage G i where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

def unit (G : Type u) [Group G] : G →* Completion G where
  toFun g := ⟨fun i => quot G i g,fun _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

@[simp] theorem proj_unit (g : G) (i : ℕ) :
    proj G i (unit G g) = quot G i g := rfl

@[simp] theorem down_proj {i j : ℕ} (h : i ≤ j) (x : Completion G) :
    down G h (proj G j x) = proj G i x := x.property _ _ h

theorem proj_surjective (G : Type u) [Group G] (i : ℕ) :
    Function.Surjective (proj G i) := by
  intro a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G i) a
  exact ⟨unit G g,rfl⟩

theorem coord_ext {x y : Completion G} (h : ∀ i, proj G i x = proj G i y) : x = y :=
  Subtype.ext (funext h)

theorem separate {x : Completion G} (h : x ≠ 1) :
    ∃ i, proj G i x ≠ 1 := by
  by_contra! h'
  exact h (coord_ext (fun i => (h' i).trans (map_one _).symm))

theorem approx (x : Completion G) (n : ℕ) :
    ∃ g : G, ∀ i ≤ n, proj G i x = quot G i g := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) (proj G n x)
  refine ⟨g,fun i hi => ?_⟩
  rw [← down_proj hi,← hg]
  rfl

theorem universal {A : Type w} [Group A] (v : ∀ n : ℕ, A →* Stage G n)
    (hv : ∀ i j (h : i ≤ j) a, down G h (v j a) = v i a) :
    ∃! f : A →* Completion G, ∀ i a, proj G i (f a) = v i a := by
  let f : A →* Completion G :=
    { toFun := fun a => ⟨fun n => v n a,fun i j h => hv i j h a⟩
      map_one' := Subtype.ext (funext fun n => map_one (v n))
      map_mul' := fun a b => Subtype.ext (funext fun n => map_mul (v n) a b) }
  exact ⟨f,fun _ _ => rfl,fun _ h => MonoidHom.ext fun x => coord_ext (fun i => h i x)⟩

def FiniteLevel (f : Completion G →* Q) : Prop :=
  ∃ n, (proj G n).ker ≤ f.ker

theorem FiniteLevel.factors {f : Completion G →* Q} {i : ℕ}
    (h : (proj G i).ker ≤ f.ker) :
    ∀ x y, proj G i x = proj G i y → f x = f y := by
  intro x y he
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  exact MonoidHom.mem_ker.mp (h (MonoidHom.mem_ker.mpr
    (by rw [map_mul,map_inv,he,mul_inv_cancel])))

theorem proj_antitone (G : Type u) [Group G] : Antitone (fun i => (proj G i).ker) := by
  intro i j h x hx
  change proj G i x = 1
  rw [← down_proj h,show proj G j x = 1 from hx,map_one]

theorem FiniteLevel.ext {f g : Completion G →* Q} (hf : FiniteLevel f)
    (hg : FiniteLevel g) (h : ∀ a : G, f (unit G a) = g (unit G a)) : f = g := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine MonoidHom.ext fun x => ?_
  obtain ⟨a,ha⟩ := approx x (max i j)
  exact (FiniteLevel.factors hi x (unit G a) (ha _ (le_max_left _ _))).trans
    ((h a).trans (FiniteLevel.factors hj x (unit G a) (ha _ (le_max_right _ _))).symm)

theorem FiniteLevel.comp {f : Completion G →* Q} (h : FiniteLevel f)
    {A : Type w} [Group A] (k : Q →* A) : FiniteLevel (k.comp f) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun x hx => MonoidHom.mem_ker.mpr ?_⟩
  rw [MonoidHom.comp_apply,show f x = 1 from hi hx,map_one]

theorem extend_nil [Group.IsNilpotent Q] (f : G →* Q) :
    ∃ g : Completion G →* Q, FiniteLevel g ∧ ∀ x, g (unit G x) = f x := by
  obtain ⟨n,hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent Q)
  let a := QuotientGroup.lift (lowerCentral G n) f (lowerCentral_le_ker f hn)
  exact ⟨a.comp (proj G n),FiniteLevel.comp (f := proj G n) ⟨n,le_rfl⟩ _,fun _ => rfl⟩

end Parafree.Pro
