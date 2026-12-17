module

public import Parafree.HmlCofiber
public import Parafree.HmlContractible
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The simplicial circle and the boundary of the meridian disk
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}

/-- The interval with both constant simplices identified. -/
abbrev Circle (n : ℕ) := {u : ℕ → ℕ // Valid n 1 u ∧ u 0 = 0 ∧ clip n u = u}

def normalized (u : ℕ → ℕ) (i : ℕ) := u i - u 0

def arc (hf : Valid n 1 f) : Circle n :=
  ⟨clip n (normalized f),clip_valid ⟨fun i j h => Nat.sub_le_sub_right (hf.1 h) _,
    (Nat.sub_le _ _).trans hf.2⟩,by rw [clip_zero,normalized,Nat.sub_self],clip_clip _ _⟩

theorem arc_at (hf : Valid n 1 f) {i : ℕ} (hi : i ≤ n) : (arc hf).val i = f i - f 0 :=
  clip_at (normalized f) hi

theorem circle_ext {x y : Circle n} (h : ∀ i, i ≤ n → x.val i = y.val i) : x = y :=
  Subtype.ext (x.property.2.2.symm.trans ((clip_eq h).trans y.property.2.2))

def circle : Shape where
  obj := Circle
  pull g hg x := arc (x.property.1.comp hg)
  congr h x := by
    apply circle_ext
    intro i hi
    rw [arc_at _ hi,arc_at _ hi,Function.comp_apply,Function.comp_apply,
      Function.comp_apply,Function.comp_apply,h i hi,h 0 (Nat.zero_le _)]
  ident x := by
    apply circle_ext
    intro i hi
    rw [arc_at _ hi]
    simp [x.property.2.1]
  trans {k m n} {f g} hf hg x := by
    apply circle_ext
    intro i hi
    rw [arc_at _ hi,arc_at _ hi,Function.comp_apply,Function.comp_apply,
      arc_at _ (hg.le hi),arc_at _ (hg.le (Nat.zero_le _))]
    simp only [Function.comp_apply]
    have ha := x.property.1.1 (hf.1 (Nat.zero_le (g 0)))
    have hb := x.property.1.1 (hf.1 (Nat.zero_le (g i)))
    omega

theorem pull_circle (x : Circle n) (hf : Valid m n f) {i : ℕ} (hi : i ≤ m) :
    (circle.pull f hf x : Circle m).val i = x.val (f i) - x.val (f 0) :=
  arc_at (x.property.1.comp hf) hi

def Full (n : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ f n = 2 ∧ ∃ i, i ≤ n ∧ f i = 1

abbrev Interior (n : ℕ) := {f : ℕ → ℕ // Valid n 2 f ∧ Full n f ∧ clip n f = f}

theorem not_full_zero (u : ℕ → ℕ) : ¬Full 0 u := by
  rintro ⟨h,h',_⟩
  omega

theorem full_clip (hf : Full n f) : Full n (clip n f) := by
  obtain ⟨h₀,hn,i,hi,he⟩ := hf
  exact ⟨by rw [clip_zero,h₀],by rw [clip_at _ le_rfl,hn],i,hi,by rw [clip_at _ hi,he]⟩

theorem missing (hf : Valid n 2 f) (hg : Valid m n g) (h : ¬Full n f) :
    ¬Full m (f ∘ g) := by
  rintro ⟨h₀,hm,i,hi,he⟩
  have ha := hf.1 (Nat.zero_le (g 0))
  have hb := hf.1 hg.2
  have hc := hf.2
  simp only [Function.comp_apply] at h₀ hm
  exact h ⟨by omega,by omega,g i,hg.le hi,he⟩

/-- Edges 01 and 12 are collapsed, and edge 02 traces the meridian. -/
def rim (hf : Valid n 2 f) : Circle n :=
  arc (f := fun i => if f 0 = 0 ∧ 2 ≤ f i then 1 else 0)
    ⟨fun i j hij => by
      have ha := hf.1 hij
      dsimp only
      split_ifs <;> omega,
     by dsimp only; split <;> omega⟩

theorem rim_at (hf : Valid n 2 f) {i : ℕ} (hi : i ≤ n) :
    (rim hf).val i = if f 0 = 0 ∧ f i = 2 then 1 else 0 := by
  change clip n (normalized (fun i => if f 0 = 0 ∧ 2 ≤ f i then 1 else 0)) i = _
  rw [clip_at _ hi,normalized]
  have := hf.le hi
  split_ifs <;> omega

theorem rim_comp (hf : Valid n 2 f) (hg : Valid m n g) (h : ¬Full n f) :
    rim (hf.comp hg) = circle.pull g hg (rim hf) := by
  apply circle_ext
  intro i hi
  rw [pull_circle _ hg hi,rim_at _ hi,rim_at _ (hg.le hi),rim_at _ (hg.le (Nat.zero_le _))]
  have ha := hf.1 (Nat.zero_le (g 0))
  have hb := hf.1 (hg.1 (Nat.zero_le i))
  have hc := hf.le (hg.le hi)
  have he := hf.1 (hg.le hi)
  have hd := hf.2
  have hh : ¬(f 0 = 0 ∧ f n = 2 ∧ f (g 0) = 1) :=
    fun hu => h ⟨hu.1,hu.2.1,g 0,hg.le (Nat.zero_le _),hu.2.2⟩
  simp only [Function.comp_apply]
  split_ifs <;> omega

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## Attaching families of meridian disks or solid tori
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

def point : Shape where
  obj _ := Unit
  pull _ _ _ := ()
  congr _ _ := rfl
  ident _ := rfl
  trans _ _ _ := rfl

/-- Boundary map from one copy of S¹ × S per index. The two
applications below use S equal to a point and S equal to a circle. -/
structure Attaching (α : Type) (S X : Shape) where
  boundary {n : ℕ} (a : α) : Circle n → S.obj n → X.obj n
  natural {m n : ℕ} {f : ℕ → ℕ} (hf : Valid m n f) (a : α) (x : Circle n) (y : S.obj n) :
    X.pull f hf (boundary a x y) = boundary a (circle.pull f hf x) (S.pull f hf y)

namespace Attaching

variable (A : Attaching α S X)

abbrev Simplex {α : Type} {S X : Shape} (_ : Attaching α S X) (n : ℕ) :=
  X.obj n ⊕ α × Interior n × S.obj n

open scoped Classical in
def disk (a : α) (hf : Valid n 2 f) (y : S.obj n) : A.Simplex n :=
  if h : Full n f then Sum.inr (a,⟨clip n f,clip_valid hf,full_clip h,clip_clip _ _⟩,y)
  else Sum.inl (A.boundary a (rim hf) y)

theorem disk_boundary (a : α) (hf : Valid n 2 f) (y : S.obj n) (h : ¬Full n f) :
    A.disk a hf y = Sum.inl (A.boundary a (rim hf) y) := by rw [disk,dif_neg h]

theorem disk_interior (a : α) (t : Interior n) (y : S.obj n) :
    A.disk a t.property.1 y = Sum.inr (a,t,y) := by
  rw [disk,dif_pos t.property.2.1]
  exact congrArg (fun u => Sum.inr (a,u,y)) (Subtype.ext t.property.2.2)

theorem disk_eq (a : α) (hf : Valid n 2 f) (hg : Valid n 2 g)
    (h : ∀ i, i ≤ n → f i = g i) (y : S.obj n) : A.disk a hf y = A.disk a hg y := by
  have he : Full n f ↔ Full n g := by
    constructor
    · rintro ⟨h₀,hn,i,hi,hu⟩
      exact ⟨(h _ (Nat.zero_le _)).symm.trans h₀,(h _ le_rfl).symm.trans hn,i,hi,
        (h i hi).symm.trans hu⟩
    · rintro ⟨h₀,hn,i,hi,hu⟩
      exact ⟨(h _ (Nat.zero_le _)).trans h₀,(h _ le_rfl).trans hn,i,hi,(h i hi).trans hu⟩
  by_cases hu : Full n f
  · rw [disk,dif_pos hu,disk,dif_pos (he.mp hu)]
    exact congrArg (fun u => Sum.inr (a,u,y)) (Subtype.ext (clip_eq h))
  have hr : rim hf = rim hg := circle_ext fun i hi => by
    rw [rim_at hf hi,rim_at hg hi,h 0 (Nat.zero_le _),h i hi]
  rw [A.disk_boundary _ _ _ hu,A.disk_boundary _ _ _ (mt he.mpr hu),hr]

def pull (hg : Valid m n g) : A.Simplex n → A.Simplex m
  | .inl x => .inl (X.pull g hg x)
  | .inr (a,t,y) => A.disk a (t.property.1.comp hg) (S.pull g hg y)

theorem pull_disk (a : α) (hf : Valid n 2 f) (hg : Valid m n g) (y : S.obj n) :
    A.pull hg (A.disk a hf y) = A.disk a (hf.comp hg) (S.pull g hg y) := by
  by_cases h : Full n f
  · rw [disk,dif_pos h,pull]
    exact A.disk_eq a ((clip_valid hf).comp hg) (hf.comp hg)
      (fun i hi => clip_at f (hg.le hi)) _
  rw [A.disk_boundary _ _ _ h,pull,A.natural,A.disk_boundary _ _ _ (missing hf hg h),
    rim_comp hf hg h]

def space : Shape where
  obj := A.Simplex
  pull _ h := A.pull h
  congr {m n} {f g} {hf hg} h x := by
    rcases x with x|⟨a,t,y⟩
    · exact congrArg Sum.inl (X.congr h x)
    rw [pull,pull,S.congr (hf := hf) (hg := hg) h y]
    exact A.disk_eq _ _ _ (fun i hi => congrArg t.val (h i hi)) _
  ident x := by
    rcases x with x|⟨a,t,y⟩
    · exact congrArg Sum.inl (X.ident x)
    rw [pull,S.ident]
    exact A.disk_interior a t y
  trans hf hg x := by
    rcases x with x|⟨a,t,y⟩
    · exact congrArg Sum.inl (X.trans hf hg x)
    rw [pull,A.pull_disk,pull,S.trans]

def base : Shape.Map X A.space where
  atLevel _ := Sum.inl
  natural _ _ := rfl

theorem reduced (h : X.Reduced) : A.space.Reduced := by
  have he (x : A.space.obj 0) : ∃ y, A.base.atLevel 0 y = x := by
    rcases x with z|⟨a,t,y⟩
    · exact ⟨z,rfl⟩
    exact False.elim (not_full_zero _ t.property.2.1)
  refine ⟨⟨A.base.atLevel 0 h.1.some⟩,⟨fun x y => ?_⟩⟩
  obtain ⟨a,rfl⟩ := he x
  obtain ⟨b,rfl⟩ := he y
  exact congrArg _ (h.2.elim a b)

end Attaching

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## Gluing a map from the exterior with maps on the attached disks
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

namespace Attaching

variable {A : Attaching α S X}

structure Data (A : Attaching α S X) (Y : Shape) where
  onBase : Shape.Map X Y
  onDisk {n : ℕ} (a : α) {f : ℕ → ℕ} (hf : Valid n 2 f) : S.obj n → Y.obj n
  natural {m n : ℕ} {f g : ℕ → ℕ} (a : α) (hf : Valid n 2 f) (hg : Valid m n g) (y : S.obj n) :
    Y.pull g hg (onDisk a hf y) = onDisk a (hf.comp hg) (S.pull g hg y)
  boundary {n : ℕ} (a : α) {f : ℕ → ℕ} (hf : Valid n 2 f) (h : ¬Full n f) (y : S.obj n) :
    onDisk a hf y = onBase.atLevel n (A.boundary a (rim hf) y)

namespace Data

variable (b : Data A Y)

def glue : Shape.Map A.space Y where
  atLevel n x := Sum.elim (b.onBase.atLevel n)
    (fun z : α × Interior n × S.obj n => b.onDisk z.1 z.2.1.property.1 z.2.2) x
  natural {m n} {g} hg x := by
    rcases x with x|⟨a,t,y⟩
    · exact b.onBase.natural hg x
    change Sum.elim _ _ (A.disk a (t.property.1.comp hg) (S.pull g hg y)) =
      Y.pull g hg (b.onDisk a t.property.1 y)
    rw [b.natural]
    by_cases h : Full m (t.val ∘ g)
    · rw [disk,dif_pos h]
      have he : b.onDisk a (clip_valid (t.property.1.comp hg)) (S.pull g hg y) =
          b.onDisk a (t.property.1.comp hg) (S.pull g hg y) := by
        let l : Valid m m (clip m id) := clip_valid (show Valid m m id from ⟨monotone_id,le_rfl⟩)
        have h₀ (U : Shape) (u : U.obj m) : U.pull _ l u = u :=
          (U.congr (hg := show Valid m m id from ⟨monotone_id,le_rfl⟩)
            (fun _ hi => clip_at id hi) u).trans (U.ident _)
        have hu := b.natural a (t.property.1.comp hg) l (S.pull g hg y)
        rw [h₀,h₀] at hu
        exact hu.symm
      exact he
    rw [A.disk_boundary _ _ _ h,b.boundary _ _ h]
    rfl

theorem on_simplex (a : α) (hf : Valid n 2 f) (y : S.obj n) :
    b.glue.atLevel n (A.disk a hf y) = b.onDisk a hf y := by
  by_cases h : Full n f
  · rw [disk,dif_pos h]
    let l : Valid n n (clip n id) := clip_valid (show Valid n n id from ⟨monotone_id,le_rfl⟩)
    have h₀ (U : Shape) (u : U.obj n) : U.pull _ l u = u :=
      (U.congr (hg := show Valid n n id from ⟨monotone_id,le_rfl⟩)
        (fun _ hi => clip_at id hi) u).trans (U.ident _)
    have hu := b.natural a hf l y
    rw [h₀,h₀] at hu
    exact hu.symm
  rw [A.disk_boundary _ _ _ h,b.boundary _ _ h]
  rfl

theorem on_exterior (x : X.obj n) :
    b.glue.atLevel n (A.base.atLevel n x) = b.onBase.atLevel n x := rfl

theorem unique (u : Shape.Map A.space Y)
    (h : ∀ i x, u.atLevel i (A.base.atLevel i x) = b.onBase.atLevel i x)
    (k : ∀ i a (t : Interior i) y, u.atLevel i (A.disk a t.property.1 y) =
      b.onDisk a t.property.1 y) : u = b.glue := by
  apply Shape.Map.ext
  intro i x
  rcases x with x|⟨a,t,y⟩
  · exact h i x
  rw [← A.disk_interior a t y,k,b.on_simplex]

end Data

end Attaching

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## The reduced group nerve and its labeled circles
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

abbrev Tuple (G : Type) [Group G] (n : ℕ) :=
  {u : ℕ → G // u 0 = 1 ∧ clip n u = u}

def bar (n : ℕ) (u : ℕ → G) : Tuple G n :=
  ⟨clip n (root u),by rw [clip_zero,root_zero],clip_clip _ _⟩

theorem bar_at (u : ℕ → G) {i : ℕ} (hi : i ≤ n) : (bar n u).val i = (u 0)⁻¹ * u i :=
  clip_at (root u) hi

theorem bar_eq {u v : ℕ → G} (h : ∀ i, i ≤ n → u i = v i) : bar n u = bar n v :=
  Subtype.ext (clip_eq (n := n) (v := root u) (w := root v) fun i hi => by rw [root,root,h i hi,h 0 (Nat.zero_le _)])

theorem tuple_eq {u v : Tuple G n} (h : ∀ i, i ≤ n → u.val i = v.val i) : u = v :=
  Subtype.ext (u.property.2.symm.trans ((clip_eq h).trans v.property.2))

theorem bar_val (u : Tuple G n) : bar n u.val = u := by
  apply tuple_eq
  intro i hi
  rw [bar_at _ hi,u.property.1,inv_one,one_mul]

theorem bar_comp (u : ℕ → G) (hf : Valid m n f) :
    bar m ((bar n u).val ∘ f) = bar m (u ∘ f) := by
  apply tuple_eq
  intro i hi
  rw [bar_at _ hi,bar_at _ hi]
  simp only [Function.comp_apply,bar_at _ (hf.le hi),bar_at _ (hf.le (Nat.zero_le _)),
    mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

/-- Partial products encode the n arrows of a simplex in the nerve. -/
def nerve (G : Type) [Group G] : Shape where
  obj := Tuple G
  pull f _ u := bar _ (u.val ∘ f)
  congr h x := bar_eq fun i hi => congrArg x.val (h i hi)
  ident x := bar_val x
  trans _hf hg _x := bar_comp _ hg

theorem pull_bar (hf : Valid m n f) (u : ℕ → G) :
    (nerve G).pull f hf (bar n u) = bar m (u ∘ f) := bar_comp _ hf

theorem reduced_nerve (G : Type) [Group G] : (nerve G).Reduced := by
  refine ⟨⟨bar 0 (fun _ => (1 : G))⟩,⟨fun x y => ?_⟩⟩
  apply tuple_eq
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,x.property.1,y.property.1]

def map (t : G →* H) : Shape.Map (nerve G) (nerve H) where
  atLevel n x := bar n (t ∘ x.val)
  natural {m n} {f} hf x := by
    rw [pull_bar hf]
    change bar m (t ∘ (bar m (x.val ∘ f)).val) = _
    apply tuple_eq
    intro i hi
    rw [bar_at _ hi,bar_at _ hi]
    simp only [Function.comp_apply,bar_at _ hi,bar_at _ (Nat.zero_le m),map_mul,map_inv,
      inv_mul_cancel,map_one,inv_one,one_mul]

theorem map_bar (t : G →* H) (u : ℕ → G) :
    (map t).atLevel n (bar n u) = bar n (t ∘ u) := by
  change bar n (t ∘ (bar n u).val) = _
  apply tuple_eq
  intro i hi
  rw [bar_at _ hi,bar_at _ hi]
  simp only [Function.comp_apply,bar_at _ hi,bar_at _ (Nat.zero_le n),map_mul,map_inv,
    inv_mul_cancel,map_one,inv_one,one_mul]

theorem map_comp (t : G →* H) (v : H →* L) :
    (map v).comp (map t) = map (v.comp t) := by
  apply Shape.Map.ext
  intro i x
  change (map v).atLevel i ((map t).atLevel i x) = _
  rw [← bar_val (x : Tuple G i),map_bar,map_bar,map_bar]
  rfl

def edge (a : G) (c : Circle n) := bar n fun i => a ^ c.val i

theorem edge_at (a : G) (c : Circle n) {i : ℕ} (hi : i ≤ n) :
    (edge a c).val i = a ^ c.val i := by
  rw [edge,bar_at _ hi,c.property.2.1,pow_zero,inv_one,one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem edge_natural (a : G) (c : Circle n) (hf : Valid m n f) :
    (nerve G).pull f hf (edge a c) = edge a (circle.pull f hf c) := by
  apply tuple_eq
  intro i hi
  change (bar m ((edge a c).val ∘ f)).val i = _
  rw [bar_at _ hi,Function.comp_apply,Function.comp_apply,edge_at _ _ (hf.le hi),
    edge_at _ _ (hf.le (Nat.zero_le _)),edge_at a (circle.pull f hf c) hi,pull_circle c hf hi]
  have h := c.property.1.1 (hf.1 (Nat.zero_le i))
  have he := Nat.add_sub_of_le h
  exact inv_mul_eq_iff_eq_mul.mpr (by rw [← pow_add,he])

theorem map_edge (t : G →* H) (a : G) (c : Circle n) :
    (map t).atLevel n (edge a c) = edge (t a) c := by
  rw [edge,map_bar,edge]
  exact bar_eq fun i _ => map_pow t a _

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## The reduced bar construction with a two-cell for each meridian
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

variable {μ : α → G} {ν : α → H} {η : α → L}

def meridians (μ : α → G) : Attaching α point (nerve G) where
  boundary a c _ := edge (μ a) c
  natural hf a x _ := edge_natural _ x hf

abbrev K (μ : α → G) := (meridians μ).space

theorem reduced (μ : α → G) : (K μ).Reduced :=
  (meridians μ).reduced (reduced_nerve _)

def simplex (μ : α → G) (n : ℕ) (u : ℕ → G) : (K μ).obj n := Sum.inl (bar n u)

def diskCell (μ : α → G) (a : α) (hf : Valid n 2 f) : (K μ).obj n :=
  (meridians μ).disk a hf ()

theorem disk_boundary (a : α) (hf : Valid n 2 f) (h : ¬Full n f) :
    diskCell μ a hf = simplex μ n (fun i => (μ a)^((rim hf).val i)) :=
  (meridians μ).disk_boundary _ _ _ h

theorem pull_simplex (μ : α → G) (u : ℕ → G) (hg : Valid m n g) :
    (K μ).pull g hg (simplex μ n u) = simplex μ m (u ∘ g) :=
  congrArg Sum.inl (pull_bar hg u)

theorem pull_diskCell (μ : α → G) (a : α) (hf : Valid n 2 f) (hg : Valid m n g) :
    (K μ).pull g hg (diskCell μ a hf) = diskCell μ a (hf.comp hg) :=
  (meridians μ).pull_disk a hf hg _

@[elab_as_elim]
theorem induction (μ : α → G) {motive : (K μ).obj n → Prop} (x : (K μ).obj n)
    (bar : ∀ u, motive (simplex μ n u))
    (disk : ∀ a (t : Interior n), motive (diskCell μ a t.property.1)) : motive x := by
  rcases x with v|⟨a,t,y⟩
  · have h := bar v.val
    exact (show simplex μ n v.val = Sum.inl v from congrArg Sum.inl (bar_val v)) ▸ h
  · have h := disk a t
    cases y
    exact (show diskCell μ a t.property.1 = Sum.inr (a,t,()) from
      (meridians μ).disk_interior a t ()) ▸ h

def data (t : G →* H) (h : ∀ a, t (μ a) = ν a) :
    Attaching.Data (meridians μ) (K ν) where
  onBase := (meridians ν).base.comp (map t)
  onDisk {_} a {_} hf _ := diskCell ν a hf
  natural a hf hg _ := pull_diskCell _ a hf hg
  boundary {_} a {_} hf h' _ := by
    rw [disk_boundary a hf h']
    change _ = Sum.inl ((map t).atLevel _ (edge (μ a) (rim hf)))
    rw [map_edge,h a]
    rfl

def induce (t : G →* H) (h : ∀ a, t (μ a) = ν a) := (data t h).glue

theorem induce_bar (t : G →* H) (h : ∀ a, t (μ a) = ν a) (u : ℕ → G) :
    (induce t h).atLevel n (simplex μ n u) = simplex ν n (t ∘ u) :=
  congrArg Sum.inl (map_bar (n := n) t u)

theorem induce_disk (t : G →* H) (h : ∀ a, t (μ a) = ν a)
    (a : α) (hf : Valid n 2 f) :
    (induce t h).atLevel n (diskCell μ a hf) = diskCell ν a hf :=
  (data t h).on_simplex a hf ()

theorem induce_comp (t : G →* H) (h : ∀ a, t (μ a) = ν a)
    (u : H →* L) (k : ∀ a, u (ν a) = η a) :
    (induce u k).comp (induce t h) = induce (u.comp t) (fun a =>
      (congrArg u (h a)).trans (k a)) := by
  apply Shape.Map.ext
  intro i x
  change (induce u k).atLevel i ((induce t h).atLevel i x) = _
  induction x using Cells.induction μ with
  | bar v => rw [induce_bar,induce_bar,induce_bar]; rfl
  | disk a t => rw [induce_disk,induce_disk,induce_disk]

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## The twisting function of a meridian disk on every simplex
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

variable {μ : α → G} {ν : α → H} {η : α → L}

def tail (f : ℕ → ℕ) (i : ℕ) := f (i+1) - 1

theorem tail_valid (hf : Valid (n+1) 2 f) : Valid n 1 (tail f) :=
  ⟨fun _ _ h => Nat.sub_le_sub_right (hf.1 (Nat.succ_le_succ h)) _,by
    have := hf.2
    unfold tail
    omega⟩

def symbol (μ : α → G) (a : α) (n : ℕ) (f : ℕ → ℕ) : Loop μ n :=
  if f 0 = 0 ∧ f 1 ≠ 0 then disk μ n a (tail f) else 1

theorem symbol_boundary (μ : α → G) (a : α) (hf : Valid (n+1) 2 f)
    (h : ¬Full (n+1) f) :
    path μ n (fun i => (μ a) ^ (rim hf).val (i+1)) = symbol μ a n f := by
  have ht := hf.le (show 1 ≤ n+1 by omega)
  have he := hf.2
  rw [symbol]
  split
  next hc =>
    by_cases hh : f 1 = 2
    · rw [disk_start μ a (show tail f 0 = 1 by rw [tail,hh])]
      apply path_eq
      intro i hi
      have ha := hf.1 (show 1 ≤ i+1 by omega)
      have hb := hf.le (Nat.succ_le_succ hi)
      have heq : f (i+1) = 2 := le_antisymm hb (hh ▸ ha)
      rw [rim_at hf (Nat.succ_le_succ hi),if_pos ⟨hc.1,heq⟩,pow_one]
    have h' : f (n+1) ≠ 2 :=
      fun hy => h ⟨hc.1,hy,1,by omega,by omega⟩
    rw [disk_end μ a (tail_valid hf) (by unfold tail; omega)]
    apply path_triv
    rw [rim_at hf (show 1 ≤ n+1 by omega),if_neg (fun hv => hh hv.2),pow_zero]
  next hc =>
    apply path_triv
    rw [rim_at hf (show 1 ≤ n+1 by omega),if_neg (by omega),pow_zero]

theorem symbol_congr (μ : α → G) (a : α) (hf : Valid (n+1) 2 f)
    (hg : Valid (n+1) 2 g) (h : ∀ i, i ≤ n+1 → f i = g i) :
    symbol μ a n f = symbol μ a n g := by
  rw [symbol,symbol,h 0 (Nat.zero_le _),h 1 (by omega)]
  split
  · exact disk_eq μ a (tail_valid hf) (tail_valid hg)
      fun i hi => by rw [tail,tail,h _ (Nat.succ_le_succ hi)]
  rfl

theorem symbol_natural (μ : α → G) (a : α) (hf : Valid (n+1) 2 f)
    (hg : Valid m n g) :
    res m g (symbol μ a n f) = symbol μ a m (f ∘ Shape.lead 0 g) *
      (symbol μ a m (f ∘ Shape.lead 1 g))⁻¹ := by
  by_cases he : f 0 = f 1
  · have hc : f ∘ Shape.lead 0 g = f ∘ Shape.lead 1 g := funext fun i => by
      cases i with
      | zero => exact he
      | succ _ => rfl
    rw [hc,mul_inv_cancel,symbol,if_neg (by omega),map_one]
  have h₀ := hf.1 (show 0 ≤ 1 by decide)
  have hi := hf.1 (show 1 ≤ g 0+1 by omega)
  by_cases hs : f 0 = 0
  · have hz : (f ∘ Shape.lead 0 g) 0 = 0 ∧ (f ∘ Shape.lead 0 g) 1 ≠ 0 :=
      ⟨hs,show f (g 0+1) ≠ 0 by omega⟩
    have hk : (f ∘ Shape.lead 1 g) 0 ≠ 0 := show f 1 ≠ 0 by omega
    rw [symbol,if_pos ⟨hs,by omega⟩,res_disk μ hg a (tail_valid hf),symbol,if_pos hz,
      symbol,if_neg (fun h => hk h.1),inv_one,mul_one]
    rfl
  have hk : (f ∘ Shape.lead 1 g) 0 ≠ 0 := show f 1 ≠ 0 by omega
  rw [symbol,if_neg (fun h => hs h.1),map_one,symbol,if_neg (fun h => hs h.1),
    symbol,if_neg (fun h => hk h.1),inv_one,mul_one]

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## From the ordinary Kan loop group of the attached simplicial set to path words
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

variable {μ : α → G} {ν : α → H} {η : α → L}

def letter (μ : α → G) {n : ℕ} : (K μ).obj (n+1) → Loop μ n
  | .inl v => path μ n (v.val ∘ Nat.succ)
  | .inr (a,t,_) => symbol μ a n t.val

theorem letter_simplex (μ : α → G) (u : ℕ → G) :
    letter μ (simplex μ (n+1) u) = path μ n (root u ∘ Nat.succ) := by
  apply path_eq
  intro i hi
  exact bar_at u (Nat.succ_le_succ hi)

theorem letter_disk (μ : α → G) (a : α) (hf : Valid (n+1) 2 f) :
    letter μ (diskCell μ a hf) = symbol μ a n f := by
  by_cases h : Full (n+1) f
  · unfold diskCell Attaching.disk
    rw [dif_pos h]
    exact symbol_congr μ a (clip_valid hf) hf (fun _ hi => clip_at f hi)
  rw [disk_boundary a hf h,letter_simplex,← symbol_boundary μ a hf h]
  apply path_eq
  intro i _
  rw [Function.comp_apply,root,(rim hf).property.2.1,pow_zero,inv_one,one_mul]

theorem root_lead_zero (u : ℕ → G) (f : ℕ → ℕ) :
    root (u ∘ Shape.lead 0 f) ∘ Nat.succ = (root u ∘ Nat.succ) ∘ f := rfl

theorem root_lead_one (u : ℕ → G) (f : ℕ → ℕ) :
    root (u ∘ Shape.lead 1 f) ∘ Nat.succ = root (root u ∘ Nat.succ) ∘ f := by
  rw [root_comp]
  rfl

theorem letter_erase (μ : α → G) (x : (K μ).obj n) :
    letter μ ((K μ).duplicate x) = 1 := by
  induction x using Cells.induction μ with
  | bar u =>
    rw [Shape.duplicate,pull_simplex,letter_simplex]
    apply path_triv
    exact inv_mul_cancel _
  | disk a t =>
    rw [Shape.duplicate,pull_diskCell,letter_disk,symbol,if_neg]
    exact fun h => h.2 h.1

def twist (μ : α → G) : Shape.Twist (K μ) (Loop μ) where
  letter := letter μ
  erase := letter_erase μ
  natural {m n} {f} hf x := by
    induction x using Cells.induction μ with
    | bar u =>
      rw [letter_simplex,res_path μ hf,pull_simplex,pull_simplex,
        letter_simplex,letter_simplex,root_lead_zero,root_lead_one]
    | disk a t =>
      rw [letter_disk,pull_diskCell,pull_diskCell,letter_disk,letter_disk,
        symbol_natural μ a t.property.1 hf]

abbrev compare (μ : α → G) := (twist μ).descend

theorem compare_letter (x : (K μ).obj (n+1)) :
    (compare μ).map n ((K μ).letter x) = letter μ x :=
  (twist μ).descend_letter _

theorem compare_natural (t : G →* H) (h : ∀ a, t (μ a) = ν a) :
    (compare ν).comp (induce t h).loops =
      (Marked.Hom.mk (μ := μ) (ν := ν) t id h).morph.comp (compare μ) := by
  let v : Marked.Hom μ ν := ⟨t,id,h⟩
  apply Morph.ext
  intro i
  apply FreeGroup.ext_hom
  intro x
  rw [← (K μ).letter_of]
  change (compare ν).map i ((induce t h).loops.map i ((K μ).letter x.val)) =
    v.map i ((compare μ).map i ((K μ).letter x.val))
  rw [Shape.Map.loops_letter,compare_letter,compare_letter]
  generalize x.val = z
  induction z using Cells.induction μ with
  | bar u =>
    rw [induce_bar,letter_simplex,letter_simplex,v.map_path]
    apply path_eq
    intro j _
    change (t (u 0))⁻¹ * t (u (j+1)) = t ((u 0)⁻¹ * u (j+1))
    rw [map_mul,map_inv]
  | disk a s =>
    rw [induce_disk,letter_disk,letter_disk,symbol,symbol]
    split
    · exact (v.map_disk a (tail_valid s.property.1)).symm
    rw [map_one]

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## Inverse on the free generators of the canonical comparison
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

variable {μ : α → G} {ν : α → H} {η : α → L}

def bead (v : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => v i

theorem bead_root (v : ℕ → G) : root (bead v) ∘ Nat.succ = v :=
  funext fun _ => by simp [bead,root]

theorem bead_normal (u : ℕ → G) :
    bead (root u ∘ Nat.succ) = root u := by
  funext i
  cases i with
  | zero => exact (root_zero u).symm
  | succ _ => rfl

theorem initial_one (μ : α → G) {v : ℕ → G} (h : v 0 = 1) :
    (K μ).letter (simplex μ (n+1) (bead v)) = 1 := by
  have he : v ∘ dup 0 = bead v := by
    funext j
    cases j with
    | zero => exact h
    | succ j => simp [dup,bead]
  rw [← he,← pull_simplex μ v (dup_valid (Nat.zero_le n))]
  exact (K μ).erase _

theorem rising (ht : Valid n 1 f) : Valid (n+1) 2 (Shape.lead 0 f) :=
  Shape.lead₀ ht

theorem lower_rising (t : ℕ → ℕ) : tail (Shape.lead 0 t) = t := rfl

def encode (μ : α → G) (n : ℕ) : Loop μ n →* (K μ).Loops n :=
  FreeGroup.lift fun
    | .bar v => (K μ).letter (simplex μ (n+1) (bead v.val))
    | .disk a t => (K μ).letter (diskCell μ a (rising t.property.1))

theorem encode_path (μ : α → G) (v : ℕ → G) :
    encode μ n (path μ n v) = (K μ).letter (simplex μ (n+1) (bead v)) := by
  by_cases hv : v 0 = 1
  · rw [path_triv μ hv,map_one,initial_one μ hv]
  rw [path,dif_neg hv,encode,FreeGroup.lift_apply_of]
  apply congrArg (K μ).letter
  apply congrArg Sum.inl
  apply bar_eq
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact clip_at v (by omega)

theorem encode_disk (μ : α → G) (a : α) (t : Cut n) :
    encode μ n (disk μ n a t.val) =
      (K μ).letter (diskCell μ a (rising t.property.1)) := by
  rw [disk_of,encode,FreeGroup.lift_apply_of]

theorem compare_encode (μ : α → G) (x : Loop μ n) :
    (compare μ).map n (encode μ n x) = x := by
  suffices he : ((compare μ).map n).comp (encode μ n) = MonoidHom.id _ from
    DFunLike.congr_fun he x
  apply FreeGroup.ext_hom
  intro z
  rw [MonoidHom.comp_apply]
  cases z with
  | bar v =>
    rw [← path_of,encode_path,compare_letter,letter_simplex,bead_root]
    rfl
  | disk a t =>
    rw [← disk_of,encode_disk,compare_letter,letter_disk,symbol,
      if_pos ⟨rfl,Nat.succ_ne_zero _⟩,lower_rising]
    rfl

theorem drop_initial (hf : Valid (n+1) 2 f) (h : f 0 = f 1) (a : α) :
    (K μ).letter (diskCell μ a hf) = 1 := by
  let g := hf.comp (skip_valid n 0)
  have he : (K μ).duplicate (diskCell μ a g) = diskCell μ a hf := by
    rw [Shape.duplicate,pull_diskCell]
    apply Attaching.disk_eq
    intro i hi
    cases i with
    | zero => exact h.symm
    | succ _ => simp [skip,dup]
  rw [← he,(K μ).erase]

theorem tail_cut (s : Interior (n+1)) (h : s.val 1 ≠ 0) :
    ∃ t : Cut n, t.val = tail s.val := by
  have hh := s.property.2.1
  obtain ⟨h₀,h₁,i,hi,he⟩ := hh
  have hv : s.val 1 = 1 := by
    have hu := s.property.1.1 (show 1 ≤ i by
      by_contra! h
      rw [show i = 0 by omega,h₀] at he
      contradiction)
    omega
  have ht : clip n (tail s.val) = tail s.val := by
    funext j
    have hj := congrFun s.property.2.2 (j+1)
    rw [clip,show min (j+1) (n+1) = min j n+1 by omega] at hj
    exact congrArg (fun u => u-1) hj
  exact ⟨⟨tail s.val,tail_valid s.property.1,by rw [tail,hv],by rw [tail,h₁],ht⟩,rfl⟩

theorem encode_interior (μ : α → G) (a : α) (s : Interior (n+1)) :
    encode μ n (symbol μ a n s.val) = (K μ).letter (diskCell μ a s.property.1) := by
  have h₀ := s.property.2.1.1
  by_cases h : s.val 1 = 0
  · rw [symbol,if_neg (by omega),map_one,drop_initial s.property.1 (h₀.trans h.symm)]
  obtain ⟨t,ht⟩ := tail_cut s h
  rw [symbol,if_pos ⟨h₀,h⟩,← ht,encode_disk]
  apply congrArg (K μ).letter
  apply Attaching.disk_eq
  intro i hi
  cases i with
  | zero => exact h₀.symm
  | succ i =>
    have hv := s.property.1.1 (show 1 ≤ i+1 by omega)
    rw [Shape.lead,ht,tail]
    omega

theorem encode_compare (μ : α → G) (x : (K μ).Loops n) :
    encode μ n ((compare μ).map n x) = x := by
  suffices he : (encode μ n).comp ((compare μ).map n) = MonoidHom.id _ from
    DFunLike.congr_fun he x
  apply FreeGroup.ext_hom
  intro z
  rw [MonoidHom.comp_apply,← (K μ).letter_of,compare_letter,MonoidHom.id_apply]
  generalize z.val = u
  induction u using Cells.induction μ with
  | bar v =>
    rw [letter_simplex,encode_path,bead_normal]
    apply congrArg (K μ).letter
    apply congrArg Sum.inl
    apply tuple_eq
    intro i hi
    rw [bar_at _ hi,bar_at _ hi,root_zero,inv_one,one_mul]
    rfl
  | disk a t =>
    rw [letter_disk,encode_interior]

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## Homotopy groups of the attached simplicial set and the path presentation
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

variable {μ : α → G} {ν : α → H} {η : α → L}

def reverse (μ : α → G) : Morph (Loop μ) (K μ).Loops where
  map := encode μ
  natural {m n} {f} hf x := by
    apply (Function.LeftInverse.injective (encode_compare (n := m) μ))
    rw [compare_encode,(compare μ).natural hf,compare_encode]

theorem compare_reverse (μ : α → G) :
    (compare μ).comp (reverse μ) = Morph.ident _ := by
  apply Morph.ext
  intro i
  exact MonoidHom.ext (compare_encode μ)

theorem reverse_compare (μ : α → G) :
    (reverse μ).comp (compare μ) = Morph.ident _ := by
  apply Morph.ext
  intro i
  exact MonoidHom.ext (encode_compare μ)

def piEquiv (μ : α → G) (n : ℕ) : (K μ).Homotopy n ≃* Pi (Loop μ) n :=
  { (compare μ).pi n with
    invFun := (reverse μ).pi n
    left_inv := fun a => by
      change (reverse μ).pi n ((compare μ).pi n a) = a
      rw [← Morph.pi_comp,reverse_compare,Morph.pi_id]
    right_inv := fun a => by
      change (compare μ).pi n ((reverse μ).pi n a) = a
      rw [← Morph.pi_comp,compare_reverse,Morph.pi_id] }

def positiveEquiv (μ : α → G) (n : ℕ) : (K μ).Positive n ≃+ GroupAt (Loop μ) n :=
  { (compare μ).atGroup n with
    invFun := (reverse μ).atGroup n
    left_inv := fun a => congrArg Additive.ofMul ((piEquiv μ (n+1)).left_inv a.toMul)
    right_inv := fun a => congrArg Additive.ofMul ((piEquiv μ (n+1)).right_inv a.toMul) }

abbrev canonical (α : Type) := unit (FreeGroup α) ∘ FreeGroup.of
abbrev orr (α : Type) := K (canonical α)

theorem orr_groups (α : Type) [Finite α] :
    (orr α).Reduced ∧ Subsingleton ((orr α).Homotopy 0) ∧
    Nonempty (Surface.second ℤ (P α) ≃+ (orr α).Positive 0) ∧
    IsAddTorsionFree ((orr α).Positive 1) ∧
    Nonempty ((orr α).Positive 1 ≃+ Whitehead.Gamma (Surface.second ℤ (P α))) := by
  obtain ⟨e⟩ := orr_pi_two α
  obtain ⟨h,⟨t⟩,_⟩ := orr_pi_three α
  have hh := orr_pi_one α
  exact ⟨reduced _,(piEquiv (canonical α) 0).injective.subsingleton,
    ⟨e.trans (positiveEquiv _ 0).symm⟩,
    QuadraticMap.transport_tf (positiveEquiv (canonical α) 1),
    ⟨(positiveEquiv _ 1).trans t.toAddEquiv⟩⟩

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## All rational homotopy ranks of the reduced mapping cone
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

open Cardinal Simultaneous Family

theorem dimension (α : Type) [Finite α] [Nontrivial α] (n : ℕ) :
    Whitehead.Large ((orr α).Positive n) := by
  let e := positiveEquiv (canonical α) n
  obtain ⟨g⟩ := orr_pi_two α
  obtain ⟨_,u,_,_,hu⟩ := integral α
  let t := u.toAddMonoidHom.comp g.symm.toAddMonoidHom
  obtain ⟨p⟩ := paths_of_connected (orr_connected α)
  obtain ⟨z,hz⟩ := separate p (orr_exact α) t (hu.comp g.symm.surjective) n
  apply Whitehead.large ((mk_le_of_injective e.injective).trans (higher_bound α n))
    (fun i => e.symm (z i))
  intro i j hij
  obtain ⟨f,hf⟩ := hz i j hij
  refine ⟨f.comp (Coeff.overZ e.toAddMonoidHom),?_⟩
  change f (e (e.symm (z i))) ≠ f (e (e.symm (z j)))
  rwa [e.apply_symm_apply,e.apply_symm_apply]

theorem rank_eq (α : Type) [Finite α] [Nontrivial α] (n : ℕ) :
    Module.rank ℚ (Whitehead.Rationalize ((orr α).Positive n)) = 2 ^ ℵ₀ := by
  obtain ⟨b⟩ := dimension α n
  have h := b.mk_eq_rank
  simp only [Cardinal.lift_id] at h
  exact h.symm.trans continuum_eq

end Cells

end Parafree.Pro.Homology.Kan

end
