module

public import Parafree.HmlSpaceGroups
public import Parafree.HmlNaturalOrr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Parafree.HmlCofiber
public import Parafree.HmlLinkHomotopy
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Bouquets of pointed circles and of their contractible cones
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

/-- A simplex of Δ[k] survives the collapse of the two outer faces
exactly when it meets both end vertices. -/
def spans (k n : ℕ) (f : ℕ → ℕ) := f 0 = 0 ∧ f n = k

abbrev Cell (k n : ℕ) :=
  {u : ℕ → ℕ // Valid n k u ∧ spans k n u ∧ clip n u = u}

abbrev W (α : Type) (k n : ℕ) := Option (α × Cell k n)

open scoped Classical in
def cell (a : α) (hf : Valid n k f) : W α k n :=
  if h : spans k n f then some (a,⟨clip n f,clip_valid hf,
    ⟨(clip_zero _ _).trans h.1,(clip_at _ le_rfl).trans h.2⟩,clip_clip _ _⟩) else none

theorem cell_of (a : α) (t : Cell k n) : cell a t.property.1 = some (a,t) := by
  rw [cell,dif_pos t.property.2.1]
  exact congrArg (fun z => some (a,z)) (Subtype.ext t.property.2.2)

theorem cell_zero (a : α) (hf : Valid n k f) (h : ¬ spans k n f) :
    cell a hf = none := by rw [cell,dif_neg h]

theorem cell_eq (a : α) (hf : Valid n k f) (hg : Valid n k g)
    (h : ∀ i, i ≤ n → f i = g i) : cell a hf = cell a hg := by
  have he : spans k n f ↔ spans k n g := by rw [spans,spans,h _ (Nat.zero_le _),h _ le_rfl]
  by_cases u : spans k n f
  · rw [cell,cell,dif_pos u,dif_pos (he.mp u)]
    exact congrArg (fun z => some (a,z)) (Subtype.ext (clip_eq h))
  rw [cell_zero a hf u,cell_zero a hg (mt he.mpr u)]

theorem of_comp (hf : Valid n k f) (hg : Valid m n g) (ht : spans k m (f ∘ g)) :
    spans k n f := by
  have ha := hf.1 (Nat.zero_le (g 0))
  have hb := hf.1 hg.2
  have hc := hf.2
  simp only [spans,Function.comp_apply] at ht
  exact ⟨by omega,by omega⟩

def restrict (hg : Valid m n g) : W α k n → W α k m
  | none => none
  | some (a,t) => cell a (t.property.1.comp hg)

theorem restrict_cell (a : α) (hf : Valid n k f) (hg : Valid m n g) :
    restrict hg (cell a hf) = cell a (hf.comp hg) := by
  by_cases h : spans k n f
  · rw [cell,dif_pos h,restrict]
    exact cell_eq a _ _ fun i hi => clip_at f (hg.le hi)
  rw [cell_zero a hf h,cell_zero a _ (mt (of_comp hf hg) h)]
  rfl

def wedge (α : Type) (k : ℕ) : Shape where
  obj := W α k
  pull _ h := restrict h
  congr h x := by
    rcases x with _|⟨a,t⟩
    · rfl
    simp only [restrict]
    apply cell_eq
    exact fun i hi => congrArg t.val (h i hi)
  ident x := by
    rcases x with _|⟨a,t⟩
    · rfl
    exact cell_of a t
  trans hf hg x := by
    rcases x with _|⟨a,t⟩
    · rfl
    exact restrict_cell a (t.property.1.comp hf) hg

theorem pull_cell (a : α) (hf : Valid n k f) (hg : Valid m n g) :
    (wedge α k).pull g hg (cell a hf) = cell a (hf.comp hg) :=
  restrict_cell a hf hg

theorem reduced (α : Type) {k : ℕ} (hk : k ≠ 0) : (wedge α k).Reduced := by
  have he (x : W α k 0) : x = none := by
    rcases x with _|⟨a,t⟩
    · rfl
    exact (hk (t.property.2.1.2.symm.trans t.property.2.1.1)).elim
  exact ⟨⟨none⟩,⟨fun x y => (he x).trans (he y).symm⟩⟩

abbrev rose (α : Type) := wedge α 1
abbrev disks (α : Type) := wedge α 2

def double (f : ℕ → ℕ) (i : ℕ) := 2 * f i

theorem double_valid (hf : Valid n 1 f) : Valid n 2 (double f) :=
  ⟨fun _ _ h => Nat.mul_le_mul_left 2 (hf.1 h),
   (Nat.mul_le_mul_left 2 hf.2).trans (by decide)⟩

def coneCell (t : Cell 1 n) : Cell 2 n :=
  ⟨double t.val,double_valid t.property.1,by
    obtain ⟨h,h'⟩ := t.property.2.1
    simp [spans,double,h,h'],funext fun i => congrArg (fun r => 2 * r)
      (congrFun t.property.2.2 i)⟩

def incl (α : Type) : Shape.Map (rose α) (disks α) where
  atLevel _ := Option.map fun z => (z.1,coneCell z.2)
  natural {m n} {f} hf x := by
    rcases x with _|⟨a,t⟩
    · rfl
    change Option.map (fun z => (z.1,coneCell z.2)) (cell a (t.property.1.comp hf)) =
      cell a ((coneCell t).property.1.comp hf)
    have he : spans 1 m (t.val ∘ f) ↔ spans 2 m ((coneCell t).val ∘ f) := by
      simp only [spans,Function.comp_apply,coneCell,double]
      omega
    by_cases h : spans 1 m (t.val ∘ f)
    · rw [cell,cell,dif_pos h,dif_pos (he.mp h)]
      rfl
    rw [cell_zero a _ h,cell_zero a _ (mt he.mpr h)]
    rfl

theorem incl_injective (α : Type) (n : ℕ) : Function.Injective ((incl α).atLevel n) := by
  rintro (_|⟨a,t⟩) (_|⟨b,u⟩) h
  · rfl
  · contradiction
  · contradiction
  have he : (a,coneCell t) = (b,coneCell u) := Option.some.inj h
  obtain ⟨rfl,hc⟩ := Prod.mk.inj he
  have hh (i : ℕ) : 2 * t.val i = 2 * u.val i := congrFun (congrArg Subtype.val hc) i
  exact congrArg (fun z => some (a,z)) (Subtype.ext (funext fun i => by have := hh i; omega))

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## A pointed simplicial contraction of the disk bouquet
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

def shrink (f t : ℕ → ℕ) (i : ℕ) := min (f i) (t i + 1)

variable {t u : ℕ → ℕ}

theorem shrink_valid (hf : Valid n 2 f) (ht : Valid n 1 t) : Valid n 2 (shrink f t) :=
  ⟨fun _ _ h => min_le_min (hf.1 h) (Nat.succ_le_succ (ht.1 h)),
    (min_le_left _ _).trans hf.2⟩

theorem shrink_spans (hf : Valid n 2 f) (t : ℕ → ℕ) (h : spans 2 n (shrink f t)) :
    spans 2 n f := by
  have := hf.2
  simp only [spans,shrink] at h
  exact ⟨by omega,by omega⟩

def squeeze (ht : Valid n 1 t) : W α 2 n → W α 2 n
  | none => none
  | some (a,y) => cell a (shrink_valid y.property.1 ht)

theorem squeeze_cell (a : α) (hf : Valid n 2 f) (ht : Valid n 1 t) :
    squeeze ht (cell a hf) = cell a (shrink_valid hf ht) := by
  by_cases h : spans 2 n f
  · rw [cell,dif_pos h,squeeze]
    apply cell_eq
    intro i hi
    exact congrArg (fun r => min r (t i+1)) (clip_at f hi)
  rw [cell_zero a hf h,cell_zero a _ (mt (shrink_spans hf t) h)]
  rfl

theorem squeeze_natural (ht : Valid n 1 t) (hf : Valid m n f) (x : W α 2 n) :
    (disks α).pull f hf (squeeze ht x) =
      squeeze (ht.comp hf) ((disks α).pull f hf x) := by
  rcases x with _|⟨a,y⟩
  · rfl
  change (disks α).pull f hf (cell a (shrink_valid y.property.1 ht)) =
    squeeze _ (cell a (y.property.1.comp hf))
  rw [pull_cell,squeeze_cell]
  rfl

theorem squeeze_eq (ht : Valid n 1 t) (hu : Valid n 1 u)
    (h : ∀ i, i ≤ n → t i = u i) (x : W α 2 n) : squeeze ht x = squeeze hu x := by
  rcases x with _|⟨a,y⟩
  · rfl
  exact cell_eq a (shrink_valid y.property.1 ht) (shrink_valid y.property.1 hu)
    fun i hi => by rw [shrink,shrink,h i hi]

def cylinder (X : Shape) : Shape where
  obj n := X.obj n × {v : ℕ → ℕ // Valid n 1 v ∧ clip n v = v}
  pull {m _} f hf x := (X.pull f hf x.1,
    ⟨clip m (x.2.val ∘ f),clip_valid (x.2.property.1.comp hf),clip_clip _ _⟩)
  congr h x := Prod.ext (X.congr h _) (Subtype.ext (clip_eq (fun _ hi => congrArg x.2.val (h _ hi))))
  ident x := Prod.ext (X.ident _) (Subtype.ext x.2.property.2)
  trans {_ _ _} {f _} hf hg x := Prod.ext (X.trans hf hg x.1)
    (Subtype.ext (clip_comp (x.2.val ∘ f) hg))

def endMap (X : Shape) (i : ℕ) (hi : i ≤ 1) : Shape.Map X (cylinder X) where
  atLevel _ x := (x,⟨fun _ => i,⟨monotone_const,hi⟩,rfl⟩)
  natural _ _ := rfl

def contraction (α : Type) : Shape.Map (cylinder (disks α)) (disks α) where
  atLevel _ x := squeeze x.2.property.1 x.1
  natural {m n} {f} hf x := by
    exact (squeeze_eq (clip_valid (x.2.property.1.comp hf)) (x.2.property.1.comp hf)
      (fun i hi => clip_at (x.2.val ∘ f) hi) ((disks α).pull f hf x.1)).trans
        (squeeze_natural x.2.property.1 hf x.1).symm

theorem squeeze_zero (x : W α 2 n) :
    squeeze (t := fun _ => 0) ⟨monotone_const,Nat.zero_le _⟩ x = none := by
  rcases x with _|⟨a,y⟩
  · rfl
  change cell a (shrink_valid (t := fun _ => 0) y.property.1 ⟨monotone_const,Nat.zero_le _⟩) = _
  apply cell_zero
  intro h
  simp only [spans,shrink] at h
  omega

theorem squeeze_one (x : W α 2 n) :
    squeeze (t := fun _ => 1) ⟨monotone_const,le_rfl⟩ x = x := by
  rcases x with _|⟨a,y⟩
  · rfl
  exact (cell_eq a (shrink_valid (t := fun _ => 1) y.property.1 ⟨monotone_const,le_rfl⟩)
    y.property.1 fun _ hi => min_eq_left (y.property.1.le hi)).trans (cell_of _ _)

def const (α : Type) : Shape.Map (disks α) (disks α) where
  atLevel _ _ := none
  natural _ _ := rfl

/-- The parameter of the cylinder is the standard simplex Δ[1]. -/
theorem contracts (α : Type) :
    (contraction α).comp (endMap (disks α) 0 (by decide)) = const α ∧
    (contraction α).comp (endMap (disks α) 1 le_rfl) = Shape.Map.unit _ ∧
    ∀ n (t : ℕ → ℕ) (ht : Valid n 1 t), squeeze (α := α) ht none = none :=
  ⟨Shape.Map.ext (fun _ x => squeeze_zero x),Shape.Map.ext (fun _ x => squeeze_one x),
    fun _ _ _ => rfl⟩

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## Boundary maps for a reduced simplicial cone
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

def label (μ : α → G) : Shape.Map (rose α) (nerve G) where
  atLevel n x := match x with
    | none => bar n (fun _ => 1)
    | some (a,y) => bar n (fun i => (μ a)^(y.val i))
  natural {m n} {f} hf x := by
    rcases x with _|⟨a,y⟩
    · exact (pull_bar hf (fun _ => (1 : G))).symm
    change (match cell a (y.property.1.comp hf) with
      | none => bar m (fun _ => (1 : G))
      | some (i,z) => bar m (fun j => (μ i)^(z.val j))) =
        (nerve G).pull f hf (bar n (fun i => (μ a)^(y.val i)))
    rw [pull_bar]
    by_cases h : spans 1 m (y.val ∘ f)
    · rw [cell,dif_pos h]
      apply bar_eq
      intro i hi
      change μ a ^ clip m (y.val ∘ f) i = _
      rw [clip_at _ hi]
      rfl
    rw [cell_zero _ _ h]
    apply tuple_eq
    intro i hi
    rw [bar_at _ hi,bar_at _ hi]
    have he := y.property.1.1 (hf.1 (Nat.zero_le i))
    have hu := y.property.1.1 (hf.1 hi)
    have ht := y.property.1.le hf.2
    simp only [spans,Function.comp_apply] at h
    simp [show y.val (f i) = y.val (f 0) by omega]

theorem label_cell (μ : α → G) (a : α) (hf : Valid n 1 f) :
    (label μ).atLevel n (cell a hf) = bar n (fun i => (μ a)^(f i)) := by
  by_cases h : spans 1 n f
  · rw [cell,dif_pos h]
    exact bar_eq (fun i hi => congrArg (fun r : ℕ => μ a ^ r) (clip_at _ hi))
  rw [cell_zero _ _ h]
  change bar n (fun _ => (1 : G)) = _
  apply tuple_eq
  intro i hi
  rw [bar_at _ hi,bar_at _ hi]
  have := hf.1 (Nat.zero_le i)
  have := hf.1 hi
  have := hf.2
  simp only [spans] at h
  simp [show f i = f 0 by omega]

theorem disk_base (μ : α → G) (a : α) (hf : Valid n 2 f) (h : ¬ spans 2 n f) :
    diskCell μ a hf = simplex μ n (fun _ => 1) := by
  rw [disk_boundary a hf (fun u => h ⟨u.1,u.2.1⟩)]
  apply congrArg Sum.inl
  apply bar_eq
  intro i hi
  rw [rim_at hf hi,if_neg (fun u => h ⟨u.1,by
    have := hf.1 hi
    have := hf.2
    omega⟩),pow_zero]

def diskLabel (μ : α → G) : Shape.Map (disks α) (K μ) where
  atLevel n x := match x with
    | none => simplex μ n (fun _ => 1)
    | some (a,y) => diskCell μ a y.property.1
  natural {m n} {f} hf x := by
    rcases x with _|⟨a,y⟩
    · exact (pull_simplex μ (fun _ => 1) hf).symm
    change (match cell a (y.property.1.comp hf) with
      | none => simplex μ m (fun _ => 1)
      | some (a,u) => diskCell μ a u.property.1) =
        (K μ).pull f hf (diskCell μ a y.property.1)
    rw [pull_diskCell]
    by_cases h : spans 2 m (y.val ∘ f)
    · rw [cell,dif_pos h]
      exact (meridians μ).disk_eq a (clip_valid (y.property.1.comp hf))
        (y.property.1.comp hf) (fun i hi => clip_at (y.val ∘ f) hi) ()
    rw [cell_zero _ _ h,disk_base _ _ _ h]

theorem diskLabel_cell (μ : α → G) (a : α) (hf : Valid n 2 f) :
    (diskLabel μ).atLevel n (cell a hf) = diskCell μ a hf := by
  by_cases h : spans 2 n f
  · rw [cell,dif_pos h]
    exact Attaching.disk_eq _ _ _ _ (fun i hi => clip_at _ hi) _
  rw [cell_zero _ _ h,disk_base _ _ _ h]
  rfl

theorem commute (μ : α → G) :
    (diskLabel μ).comp (incl α) = (meridians μ).base.comp (label μ) := by
  apply Shape.Map.ext
  intro i x
  rcases x with _|⟨a,y⟩
  · rfl
  change diskCell μ a (coneCell y).property.1 = simplex μ i (fun j => μ a ^ (y.val j))
  rw [disk_boundary a _ (by
    rintro ⟨_,_,j,hj,h⟩
    change 2 * y.val j = 1 at h
    omega)]
  apply congrArg Sum.inl
  apply bar_eq
  intro j hj
  rw [rim_at _ hj]
  have hy : y.val j ≤ 1 := y.property.1.le hj
  apply congrArg (fun r : ℕ => μ a ^ r)
  change (if 2 * y.val 0 = 0 ∧ 2 * y.val j = 2 then 1 else 0) = y.val j
  have h0 := y.property.2.1.1
  split_ifs <;> omega

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## Universal property of the simplicial mapping cone with a based bouquet as source
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

theorem incl_boundary (a : α) (hf : Valid n 2 f) (h : ¬Full n f) :
    (incl α).atLevel n (cell a (rim hf).property.1) = cell a hf := by
  by_cases ht : spans 2 n f
  · have hs : spans 1 n (rim hf).val :=
      ⟨(rim hf).property.2.1,by rw [rim_at hf le_rfl,if_pos (show f 0 = 0 ∧ f n = 2 from ht)]⟩
    rw [cell,dif_pos hs,cell,dif_pos ht]
    apply congrArg (fun y => some (a,y))
    apply Subtype.ext
    funext j
    change 2 * clip n (rim hf).val j = clip n f j
    rw [clip,clip, rim_at hf (min_le_right j n)]
    have hne : f (min j n) ≠ 1 :=
      fun he => h ⟨ht.1,ht.2,_,min_le_right j n,he⟩
    have := hf.le (min_le_right j n)
    rw [if_congr (show (f 0 = 0 ∧ f (min j n) = 2) ↔ f (min j n) = 2 from
      and_iff_right ht.1) rfl rfl]
    split <;> omega
  have hs : ¬ spans 1 n (rim hf).val := by
    intro hu
    have hv := hu.2
    rw [rim_at hf le_rfl,if_neg (show ¬(f 0 = 0 ∧ f n = 2) from ht)] at hv
    contradiction
  rw [cell_zero _ _ hs,cell_zero _ _ ht]
  rfl

variable {Y : Shape} {μ : α → G}
    (b : Shape.Map (nerve G) Y) (c : Shape.Map (disks α) Y)
    (h : c.comp (incl α) = b.comp (label μ))

def extend (h : c.comp (incl α) = b.comp (label μ)) :
    Attaching.Data (meridians μ) Y where
  onBase := b
  onDisk {_} a {_} hf _ := c.atLevel _ (cell a hf)
  natural a hf hg _ := (c.natural hg (cell a hf)).symm.trans
    (congrArg (c.atLevel _) (pull_cell a hf hg))
  boundary {_} a {_} hf ht _ := by
    rw [← incl_boundary a hf ht]
    have he := congrArg (fun v => Shape.Map.atLevel v _ (cell a (rim hf).property.1)) h
    change c.atLevel _ _ = b.atLevel _ ((label μ).atLevel _ _) at he
    rw [label_cell] at he
    exact he

include h in
theorem universal :
    ∃! u : Shape.Map (K μ) Y, u.comp (meridians μ).base = b ∧ u.comp (diskLabel μ) = c := by
  let v := extend b c h
  refine ⟨v.glue,⟨rfl,?_⟩,?_⟩
  · apply Shape.Map.ext
    intro j x
    rcases x with _|⟨a,y⟩
    · exact congrArg (fun w => Shape.Map.atLevel w j none) h.symm
    change v.glue.atLevel j ((diskLabel μ).atLevel j (some (a,y))) = _
    rw [← cell_of a y,diskLabel_cell]
    exact v.on_simplex a y.property.1 ()
  · intro u hu
    apply v.unique
    · intro j x
      exact congrArg (fun w => Shape.Map.atLevel w j x) hu.1
    · intro j a t y
      cases y
      change u.atLevel j (diskCell μ a t.property.1) = _
      rw [← diskLabel_cell]
      exact congrArg (fun w => Shape.Map.atLevel w j (cell a t.property.1)) hu.2

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## The pushout square in the category of simplicial sets
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open CategoryTheory CategoryTheory.Limits

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

theorem universal_set (μ : α → G) {A : SSet.{0}}
    (b : (Cells.nerve G).toSSet ⟶ A) (c : (disks α).toSSet ⟶ A)
    (h : (label μ).asNat ≫ b = (incl α).asNat ≫ c) :
    ∃! u : (K μ).toSSet ⟶ A, (meridians μ).base.asNat ≫ u = b ∧ (diskLabel μ).asNat ≫ u = c := by
  obtain ⟨e⟩ := Shape.back A
  obtain ⟨p,hp⟩ := (Shape.maps _ _).surjective (b ≫ e.inv)
  obtain ⟨q,hq⟩ := (Shape.maps _ _).surjective (c ≫ e.inv)
  change p.asNat = b ≫ e.inv at hp
  change q.asNat = c ≫ e.inv at hq
  have hw : q.comp (incl α) = p.comp (label μ) := by
    apply (Shape.maps _ _).injective
    change (q.comp (incl α)).asNat = (p.comp _).asNat
    rw [Shape.nat_comp,Shape.nat_comp,hp,hq,← Category.assoc,← Category.assoc,h]
  obtain ⟨u,⟨hu,hv⟩,ht⟩ := universal p q hw
  refine ⟨u.asNat ≫ e.hom,⟨?_,?_⟩,?_⟩
  · rw [← Category.assoc,← Shape.nat_comp,hu,hp,Category.assoc,e.inv_hom_id,Category.comp_id]
  · rw [← Category.assoc,← Shape.nat_comp,hv,hq,Category.assoc,e.inv_hom_id,Category.comp_id]
  · rintro w ⟨hw₁,hw₂⟩
    obtain ⟨r,hr⟩ := (Shape.maps _ _).surjective (w ≫ e.inv)
    change r.asNat = w ≫ e.inv at hr
    have hh : r = u := by
      apply ht
      constructor
      · apply (Shape.maps _ _).injective
        change (r.comp _).asNat = p.asNat
        rw [Shape.nat_comp,hr,hp,← Category.assoc,hw₁]
      · apply (Shape.maps _ _).injective
        change (r.comp _).asNat = q.asNat
        rw [Shape.nat_comp,hr,hq,← Category.assoc,hw₂]
    rw [← hh,hr,Category.assoc,e.inv_hom_id,Category.comp_id]

theorem pushout (μ : α → G) :
    IsPushout (label μ).asNat (incl α).asNat (meridians μ).base.asNat (diskLabel μ).asNat := by
  have he : (label μ).asNat ≫ (meridians μ).base.asNat =
      (incl α).asNat ≫ (diskLabel μ).asNat := by
    rw [← Shape.nat_comp,← Shape.nat_comp,commute]
  let d (s : PushoutCocone (label μ).asNat (incl α).asNat) :=
    universal_set μ s.inl s.inr s.condition
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk he (fun s => (d s).choose)
    (fun s => (d s).choose_spec.1.1) (fun s => (d s).choose_spec.1.2)
    (fun s u hu hv => (d s).choose_spec.2 u ⟨hu,hv⟩))

theorem mono (α : Type) : Mono (incl α).asNat := by
  constructor
  intro Z b c he
  apply SSet.hom_ext
  intro i
  apply ConcreteCategory.hom_ext
  intro x
  exact incl_injective α i.unop.len (ConcreteCategory.congr_hom (congrArg
    (fun u => NatTrans.app u i) he) x)

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## The cone boundary really induces the prescribed map of fundamental groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

abbrev toEmpty (G : Type) [Group G] := (meridians (BarSpace.none G)).base

def removeEmpty (G : Type) [Group G] :
    Shape.Map (K (BarSpace.none G)) (nerve G) where
  atLevel _ x := Sum.elim id (fun z => Empty.elim z.1) x
  natural _ x := by
    rcases x with x|⟨a,t,y⟩
    · rfl
    exact Empty.elim a

theorem to_remove (G : Type) [Group G] :
    (toEmpty G).comp (removeEmpty G) = Shape.Map.unit _ := by
  apply Shape.Map.ext
  intro i x
  rcases x with x|⟨a,t,y⟩
  · rfl
  exact Empty.elim a

def emptyIso (G : Type) [Group G] (n : ℕ) :
    (nerve G).Homotopy n ≃* (K (BarSpace.none G)).Homotopy n :=
  { (toEmpty G).loops.pi n with
    invFun := (removeEmpty G).loops.pi n
    left_inv := fun a => by
      change (removeEmpty G).loops.pi n ((toEmpty G).loops.pi n a) = a
      rw [← Morph.pi_comp,← Shape.Map.loops_comp,
        show (removeEmpty G).comp (toEmpty G) = Shape.Map.unit _ from rfl,
        Shape.Map.loops_ident,Morph.pi_id]
    right_inv := fun a => by
      change (toEmpty G).loops.pi n ((removeEmpty G).loops.pi n a) = a
      rw [← Morph.pi_comp,← Shape.Map.loops_comp,to_remove,
        Shape.Map.loops_ident,Morph.pi_id] }

def barIso (G : Type) [Group G] (n : ℕ) :
    (nerve G).Homotopy n ≃* Pi (BarSpace.BG G) n :=
  (emptyIso G n).trans (piEquiv (BarSpace.none G) n)

def piBase (G : Type) [Group G] : G ≃* (nerve G).Homotopy 0 :=
  (BarSpace.fundamental G).trans (barIso G 0).symm

theorem classifies_nerve (G : Type) [Group G] : Classifies G (nerve G).Loops := by
  refine ⟨⟨piBase G⟩,fun i => ?_⟩
  have := (BarSpace.classifies G).2 i
  exact (barIso G (i+1)).injective.subsingleton

def petal (n : ℕ) (a : α) := cell a (step_valid (n+1) 1)

def twig (α : Type) (n : ℕ) : FreeGroup α →* (rose α).Loops n :=
  FreeGroup.lift fun a => (rose α).letter (petal n a)

theorem twig_of (a : α) :
    twig α n (FreeGroup.of a) = (rose α).letter (petal n a) := FreeGroup.lift_apply_of

theorem read_twig (μ : α → G) (a : α) (n : ℕ) :
    (compare (BarSpace.none G)).map n
      ((toEmpty G).loops.map n ((label μ).loops.map n (twig α n (FreeGroup.of a)))) =
    point (BarSpace.none G) n (μ a) := by
  rw [twig_of]
  erw [Shape.Map.loops_letter,Shape.Map.loops_letter,compare_letter,petal,label_cell]
  change Cells.letter _ (simplex (BarSpace.none G) (n+1)
    (fun i => μ a ^ step 1 i)) = _
  rw [letter_simplex]
  apply path_eq
  intro i _
  simp [root,step]

def loops (α : Type) : FreeGroup α →* (rose α).Homotopy 0 :=
  cls.comp ((twig α 0).codRestrict (Z _ 0) fun _ => Subgroup.mem_top _)

theorem read_loops (μ : α → G) :
    ((label μ).loops.pi 0).comp (loops α) = (piBase G).toMonoidHom.comp (FreeGroup.lift μ) := by
  apply FreeGroup.ext_hom
  intro a
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  apply (barIso G 0).injective
  change _ = barIso G 0 ((barIso G 0).symm (BarSpace.fundamental G (μ a)))
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact congrArg q (read_twig μ a 0)

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## The bouquet is a classifying space for the free group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

theorem first_edge (y : Cell 1 (n+1)) (h : y.val 1 = 0) (a : α) :
    some (a,y) ∈ Set.range ((rose α).duplicate (n := n)) := by
  refine ⟨cell a (y.property.1.comp (skip_valid _ 0)),?_⟩
  refine (pull_cell a (y.property.1.comp (skip_valid _ 0))
    (dup_valid (Nat.zero_le n))).trans (Eq.trans ?_ (cell_of a y))
  apply cell_eq
  intro i hi
  cases i with
  | zero => exact h.trans y.property.2.1.1.symm
  | succ i => simp [skip,dup]

theorem unique_letter (z : (rose α).Letters n) :
    ∃ a : α, twig α n (FreeGroup.of a) = FreeGroup.of z := by
  obtain ⟨(_|⟨a,y⟩),hz⟩ := z
  · exact False.elim (hz ⟨none,rfl⟩)
  have he : y.val 1 ≠ 0 := fun h => hz (first_edge y h a)
  refine ⟨a,?_⟩
  rw [twig_of,← (rose α).letter_of]
  apply congrArg (rose α).letter
  change cell a (step_valid (n+1) 1) = some (a,y)
  rw [← cell_of]
  apply cell_eq
  intro i hi
  cases i with
  | zero => exact y.property.2.1.1.symm
  | succ i =>
    have := y.property.1.le hi
    have := y.property.1.1 (show 1 ≤ i+1 by omega)
    rw [step,if_neg (by omega)]
    omega

theorem twig_onto : Function.Surjective (twig α n) := by
  intro x
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨1,map_one _⟩
  | of a =>
    obtain ⟨u,hu⟩ := unique_letter a
    exact ⟨_,hu⟩
  | inv_of a ha =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨u⁻¹,by rw [map_inv,hu]⟩
  | mul a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u*v,by rw [map_mul,hu,hv]⟩

theorem free_inverse (α : Type) :
    (piBase (FreeGroup α)).symm.toMonoidHom.comp
      (((label (FreeGroup.of : α → FreeGroup α)).loops.pi 0).comp (loops α)) =
    MonoidHom.id _ := by
  rw [read_loops]
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  exact MulEquiv.symm_apply_apply _ _

def piRose (α : Type) : FreeGroup α ≃* (rose α).Homotopy 0 :=
  MulEquiv.ofBijective (loops α) ⟨by
    intro x y he
    have hh := DFunLike.congr_fun (free_inverse α)
    simp only [MonoidHom.comp_apply,MonoidHom.id_apply] at hh
    exact (hh x).symm.trans (by rw [he,hh]),by
    intro x
    obtain ⟨z,hz⟩ := cls_surj x
    obtain ⟨w,hw⟩ := twig_onto z.val
    exact ⟨w,(congrArg cls (show (twig α 0).codRestrict (Z _ 0) (fun _ => Subgroup.mem_top _) w = z
      from Subtype.ext hw)).trans hz⟩⟩

theorem restrict_twig (hf : Valid m n f) (x : FreeGroup α) :
    res m f (twig α n x) = twig α m x := by
  suffices hh : (res m f).comp (twig α n) = twig α m from DFunLike.congr_fun hh x
  apply FreeGroup.ext_hom
  intro a
  rw [MonoidHom.comp_apply,twig_of,twig_of]
  refine ((rose α).universal.natural hf (petal n a)).trans ?_
  have h₀ : (rose α).pull _ (Shape.lead₀ hf) (petal n a) = petal m a := by
    rw [petal,pull_cell,petal]
    apply cell_eq
    intro i hi
    cases i <;> simp [Shape.lead,step]
  have h₁ : (rose α).pull _ (Shape.lead₁ hf) (petal n a) = none := by
    rw [petal,pull_cell]
    exact cell_zero _ _ fun h => absurd h.1 (by simp [step,Shape.lead] : step 1 (Shape.lead 1 f 0) ≠ 0)
  change (rose α).letter _ * ((rose α).letter _)⁻¹ = _
  rw [h₀,h₁,show (rose α).letter (n := m) none = 1 from (rose α).erase none,inv_one,mul_one]

theorem classifies_rose (α : Type) : Classifies (FreeGroup α) (rose α).Loops := by
  refine ⟨⟨piRose α⟩,fun i => ?_⟩
  have hh (x : (rose α).Homotopy (i+1)) : x = 1 := by
    obtain ⟨z,rfl⟩ := cls_surj x
    obtain ⟨w,hw⟩ := twig_onto z.val
    have he := mem_Z.mp z.property 0 (Nat.zero_le _)
    rw [← hw,d,restrict_twig (skip_valid _ _)] at he
    have hz : z = 1 := Subtype.ext <| hw.symm.trans (by
      rw [← restrict_twig (dup_valid (Nat.zero_le i)) w,he,map_one]
      rfl)
    rw [hz,map_one]
  exact ⟨fun x y => (hh x).trans (hh y).symm⟩

theorem induces (μ : α → G) (x : FreeGroup α) :
    (label μ).loops.pi 0 (piRose α x) = piBase G (FreeGroup.lift μ x) :=
  DFunLike.congr_fun (read_loops μ) x

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## A contraction of the disk object as a mathlib simplicial set
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory CategoryTheory.ConcreteCategory OrdinalMaps

namespace Shape

variable (S : Shape) {n : ℕ}

theorem delta_apply (i : Fin (n+2)) (x : S.obj (n+1)) :
    S.toSSet.δ i x = S.pull _ (skip_valid _ i.val) x := S.congr (expand_delta i) _

theorem sigma_apply (i : Fin (n+1)) (x : S.obj n) :
    S.toSSet.σ i x = S.pull _ (dup_valid (Nat.le_of_lt_succ i.isLt)) x :=
  S.congr (expand_sigma i) _

end Shape

namespace Bouquet

open Cells

variable {α G : Type} [Group G] {m n k : ℕ} {f g : ℕ → ℕ}

def sweep (i : Fin (n+1)) (x : W α 2 n) : W α 2 (n+1) :=
  squeeze (step_valid (n+1) (i.val+1))
    ((disks α).pull _ (dup_valid (Nat.le_of_lt_succ i.isLt)) x)

theorem agree {t u : ℕ → ℕ} (ht : Valid m 1 t) (hu : Valid m 1 u)
    (hf : Valid m n f) (hg : Valid m n g) (x : W α 2 n)
    (h : ∀ i, i ≤ m → t i = u i) (h' : ∀ i, i ≤ m → f i = g i) :
    squeeze ht ((disks α).pull _ hf x) = squeeze hu ((disks α).pull _ hg x) := by
  erw [squeeze_eq ht hu h,(disks α).congr (hf := hf) (hg := hg) h']

theorem sweep_start (x : W α 2 n) :
    (disks α).toSSet.δ (0 : Fin (n+2)) (sweep 0 x) = x := by
  erw [Shape.delta_apply,sweep,squeeze_natural,Shape.trans]
  have h : Valid n 1 (fun _ => 1) := ⟨monotone_const,le_rfl⟩
  have e : Valid n n id := ⟨monotone_id,le_rfl⟩
  refine Eq.trans (agree _ h _ e x ?_ ?_) ?_
  · intro j hj
    simp [step,skip]
  · intro j hj
    simp [dup,skip]
  · erw [Shape.ident,squeeze_one]

theorem sweep_end (x : W α 2 n) :
    (disks α).toSSet.δ (Fin.last (n+1)) (sweep (Fin.last n) x) = none := by
  erw [Shape.delta_apply,sweep,squeeze_natural]
  have h : Valid n 1 (fun _ => 0) := ⟨monotone_const,Nat.zero_le _⟩
  refine Eq.trans (squeeze_eq _ h ?_ _) (squeeze_zero _)
  intro j hj
  simp [step,skip,show j < n+1 by omega]

def diskHomotopy (α : Type) :
    SimplicialObject.Homotopy (const α).asNat (𝟙 (disks α).toSSet) where
  h i := ↾sweep i
  h_zero_comp_δ_zero _ := ConcreteCategory.hom_ext _ _ sweep_start
  h_last_comp_δ_last _ := ConcreteCategory.hom_ext _ _ sweep_end
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change i.val ≤ j.val at hij
    apply ConcreteCategory.hom_ext
    intro x
    change (disks α).toSSet.δ i.castSucc (sweep j.succ x) = sweep j ((disks α).toSSet.δ i x)
    erw [Shape.delta_apply,Shape.delta_apply,sweep,sweep,squeeze_natural,Shape.trans,Shape.trans]
    apply agree <;> intro k hk <;>
      simp only [Function.comp_apply,step,skip,dup,Fin.val_castSucc,Fin.val_succ] <;>
      split_ifs <;> omega
  h_succ_comp_δ_castSucc_succ j := by
    apply ConcreteCategory.hom_ext
    intro x
    change (disks α).toSSet.δ j.castSucc.succ (sweep j.succ x) =
      (disks α).toSSet.δ j.castSucc.succ (sweep j.castSucc x)
    erw [Shape.delta_apply,Shape.delta_apply,sweep,sweep,squeeze_natural,squeeze_natural,
      Shape.trans,Shape.trans]
    apply agree <;> intro k hk <;>
      simp only [Function.comp_apply,step,skip,dup,Fin.val_castSucc,Fin.val_succ] <;>
      split_ifs <;> omega
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change j.val < i.val at hji
    apply ConcreteCategory.hom_ext
    intro x
    change (disks α).toSSet.δ i.succ (sweep j.castSucc x) = sweep j ((disks α).toSSet.δ i x)
    erw [Shape.delta_apply,Shape.delta_apply,sweep,sweep,squeeze_natural,Shape.trans,Shape.trans]
    apply agree <;> intro k hk <;>
      simp only [Function.comp_apply,step,skip,dup,Fin.val_castSucc,Fin.val_succ] <;>
      split_ifs <;> omega
  h_comp_σ_castSucc_of_le i j hij := by
    apply ConcreteCategory.hom_ext
    intro x
    change (disks α).toSSet.σ i.castSucc (sweep j x) = sweep j.succ ((disks α).toSSet.σ i x)
    erw [Shape.sigma_apply,Shape.sigma_apply,sweep,sweep,squeeze_natural,Shape.trans,Shape.trans]
    apply agree <;> intro k hk <;>
      simp only [Function.comp_apply,step,dup,Fin.val_castSucc,Fin.val_succ] <;>
      split_ifs <;> omega
  h_comp_σ_succ_of_lt i j hji := by
    apply ConcreteCategory.hom_ext
    intro x
    change (disks α).toSSet.σ i.succ (sweep j x) = sweep j.castSucc ((disks α).toSSet.σ i x)
    erw [Shape.sigma_apply,Shape.sigma_apply,sweep,sweep,squeeze_natural,Shape.trans,Shape.trans]
    apply agree <;> intro k hk <;>
      simp only [Function.comp_apply,step,dup,Fin.val_castSucc,Fin.val_succ] <;>
      split_ifs <;> omega

end Bouquet

end Parafree.Pro.Homology.Kan

end

/-!
## A simplicial mapping cone of the map of classifying spaces
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory

namespace Bouquet

variable {α G : Type} [Group G]

/-- A model of the cofiber of Bj. The left leg is the inclusion of the
bouquet of boundary circles in a contractible bouquet of disks. Both
classifying spaces and the induced map are computed in the loop model. -/
theorem cofiber (j : FreeGroup α →* G) :
    let μ := j ∘ FreeGroup.of
    (rose α).Reduced ∧ (Cells.nerve G).Reduced ∧
    Classifies (FreeGroup α) (rose α).Loops ∧ Classifies G (Cells.nerve G).Loops ∧
    (∀ x, (label μ).loops.pi 0 (piRose α x) = piBase G (j x)) ∧
    Mono (incl α).asNat ∧
    Nonempty (SimplicialObject.Homotopy (const α).asNat (𝟙 (disks α).toSSet)) ∧
    IsPushout (label μ).asNat (incl α).asNat (Cells.meridians μ).base.asNat
      (diskLabel μ).asNat ∧
    Nonempty ((Cells.nerve G).toSSet ≅ CategoryTheory.nerve (SingleObj G)) := by
  let μ := j ∘ FreeGroup.of
  have he : FreeGroup.lift μ = j := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  exact ⟨reduced α (by decide),Cells.reduced_nerve G,classifies_rose α,classifies_nerve G,
    fun x => (induces μ x).trans (congrArg (piBase G) (DFunLike.congr_fun he x)),
    mono α,⟨diskHomotopy α⟩,pushout μ,⟨Cells.nerveIso G⟩⟩

end Bouquet

end Parafree.Pro.Homology.Kan

end
