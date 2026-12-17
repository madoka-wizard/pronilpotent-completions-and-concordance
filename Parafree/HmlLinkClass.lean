module

public import Parafree.HmlSpaceGroups
public import Parafree.HmlDecision
public import Parafree.HmlSimplicialGroups
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Peripheral labels and filling a torus by projection onto the meridian disk
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

variable {k m n : ℕ} {f g : ℕ → ℕ}
variable {X Y S T : Shape} {α : Type}

variable {G H L : Type} [Group G] [Group H] [Group L]

def torus (a b : G) (x y : Circle n) := bar n fun i => a ^ x.val i * b ^ y.val i

theorem torus_at (a b : G) (x y : Circle n) {i : ℕ} (hi : i ≤ n) :
    (torus a b x y).val i = a ^ x.val i * b ^ y.val i := by
  rw [torus,bar_at _ hi,x.property.2.1,y.property.2.1,pow_zero,pow_zero,one_mul,inv_one,one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem torus_pull {a b : G} (h : Commute a b) (x y : Circle n) (hg : Valid m n g) :
    (nerve G).pull g hg (torus a b x y) =
      torus a b (circle.pull g hg x) (circle.pull g hg y) := by
  apply tuple_eq
  intro i hi
  change (bar m ((torus a b x y).val ∘ g)).val i = _
  rw [bar_at _ hi,Function.comp_apply,Function.comp_apply,
    torus_at _ _ _ _ (hg.le (Nat.zero_le _)),torus_at _ _ _ _ (hg.le hi),
    torus_at a b (circle.pull g hg x) (circle.pull g hg y) hi,pull_circle x hg hi,pull_circle y hg hi,inv_mul_eq_iff_eq_mul]
  have hx := x.property.1.1 (hg.1 (Nat.zero_le i))
  have hy := y.property.1.1 (hg.1 (Nat.zero_le i))
  rw [mul_assoc,← mul_assoc (b ^ y.val (g 0)),((h.symm.pow_left _).pow_right _).eq,
    mul_assoc (a ^ (x.val (g i) - x.val (g 0))),← pow_add,Nat.add_sub_of_le hy,
    ← mul_assoc,← pow_add,Nat.add_sub_of_le hx]

theorem torus_map {a b : G} (t : G →* H) (h : t b = 1) (x y : Circle n) :
    (map t).atLevel n (torus a b x y) = edge (t a) x := by
  rw [torus,map_bar,edge]
  apply bar_eq
  intro i _
  rw [Function.comp_apply,map_mul,map_pow,map_pow,h,one_pow,mul_one]

structure Exterior (α : Type) (G : Type) [Group G] (m l : α → G) where
  body : Shape
  based : body.Reduced
  filling : Attaching α circle body
  classify : Shape.Map body (nerve G)
  peripheral {n : ℕ} (i : α) (x y : Circle n) :
    classify.atLevel n (filling.boundary i x y) = torus (m i) (l i) x y

namespace Exterior

variable {a b : α → G} {μ : α → H} {ν : α → L}

/-- A universal target for based classifying maps with these
boundary values. No presentation or topology assumption on G. -/
def universal (a b : α → G) (h : ∀ i, Commute (a i) (b i)) : Exterior α G a b where
  body := nerve G
  based := reduced_nerve G
  filling := ⟨fun i x y => torus (a i) (b i) x y,fun hg i x y => torus_pull (h i) x y hg⟩
  classify := Shape.Map.unit _
  peripheral _ _ _ := rfl

variable (E : Exterior α G a b)

abbrev filled := E.filling.space

theorem reduced : E.filled.Reduced := E.filling.reduced E.based

/-- On the exterior use the classifying map. On the full solid torus
the longitudinal circle coordinate is discarded. -/
def data (t : G →* H) (ha : ∀ i, t (a i) = μ i) (hb : ∀ i, t (b i) = 1) :
    Attaching.Data E.filling (K μ) where
  onBase := (meridians μ).base.comp ((map t).comp E.classify)
  onDisk {_} i {_} hf _ := diskCell μ i hf
  natural i hf hg _ := pull_diskCell μ i hf hg
  boundary {_} i {_} hf h y := by
    rw [disk_boundary i hf h]
    change _ = Sum.inl ((map t).atLevel _ (E.classify.atLevel _
      (E.filling.boundary i (rim hf) y)))
    erw [E.peripheral i (rim hf) y,torus_map t (hb i),ha i]
    rfl

def representative (t : G →* H) (ha : ∀ i, t (a i) = μ i) (hb : ∀ i, t (b i) = 1) :
    Shape.Map E.filled (K μ) :=
  (E.data t ha hb).glue

theorem on_body (t : G →* H) (ha : ∀ i, t (a i) = μ i) (hb : ∀ i, t (b i) = 1)
    (x : E.body.obj n) : (E.representative t ha hb).atLevel n (E.filling.base.atLevel n x) =
      Sum.inl ((map t).atLevel n (E.classify.atLevel n x)) := rfl

theorem on_solid (t : G →* H) (ha : ∀ i, t (a i) = μ i) (hb : ∀ i, t (b i) = 1)
    (i : α) (hf : Valid n 2 f) (y : Circle n) :
    (E.representative t ha hb).atLevel n (E.filling.disk i hf y) = diskCell μ i hf :=
  (E.data t ha hb).on_simplex i hf y

theorem post (t : G →* H) (ha : ∀ i, t (a i) = μ i) (hb : ∀ i, t (b i) = 1)
    (v : H →* L) (hv : ∀ i, v (μ i) = ν i) :
    (induce v hv).comp (E.representative t ha hb) = E.representative (v.comp t)
      (fun i => (congrArg v (ha i)).trans (hv i))
      (fun i => (congrArg v (hb i)).trans (map_one v)) := by
  apply Attaching.Data.unique
  · intro j x
    change (induce v hv).atLevel j ((E.representative t ha hb).atLevel j
      (E.filling.base.atLevel j x)) = Sum.inl ((map (v.comp t)).atLevel j (E.classify.atLevel j x))
    rw [on_body,← map_comp]
    rfl
  · intro j i u y
    change (induce v hv).atLevel j ((E.representative t ha hb).atLevel j
      (E.filling.disk i u.property.1 y)) = diskCell ν i u.property.1
    erw [E.on_solid t ha hb i u.property.1 y,induce_disk]

end Exterior

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## The Orr class on a filled exterior with vanishing Milnor numbers
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Kan

variable {α G : Type} [Group G] {m : FreeGroup α →* G} {l : α → G}

abbrev Based (m : FreeGroup α →* G) (l : α → G) :=
  Cells.Exterior α G (m ∘ FreeGroup.of) l

namespace Realization

variable (h : Stages m) (hl : ∀ i n, l i ∈ lowerCentral G n) (E : Based m l)

abbrev labels := meridians h ∘ FreeGroup.of

def smallerMap : Shape.Map E.filled (Cells.K (labels h)) :=
  E.representative (onto h) (fun _ => rfl) (fun i => longitude h (hl i))

def toCompletion : Shape.Map (Cells.K (labels h)) (Cells.orr α) :=
  Cells.induce (image h).subtype (fun i => link_meridian h (FreeGroup.of i))

/-- The extension of the exterior map coming from all nilpotent quotients.
This definition uses the map to P directly. -/
def orrMap : Shape.Map E.filled (Cells.orr α) :=
  E.representative (linkMap h) (fun i => link_meridian h (FreeGroup.of i))
    (fun i => congrArg Subtype.val (longitude h (hl i)))

theorem factor :
    orrMap h hl E = (toCompletion h).comp (smallerMap h hl E) :=
  (E.post (onto h) (μ := labels h) (ν := Cells.canonical α) (fun _ => rfl)
    (fun i => longitude h (hl i)) (image h).subtype
    (fun i => link_meridian h (FreeGroup.of i))).symm

/-- Apply the representing map to the based three-sphere class of a filling.
We prove vanishing for every possible input class. -/
def theta (z : E.filled.Positive 1) : (Cells.orr α).Positive 1 :=
  (orrMap h hl E).induced 1 z

variable [Finite α] [Group.FG G]

theorem small_pi (hn : Subgroup.normalClosure (Set.range m) = ⊤) (n : ℕ) :
    Subsingleton ((Cells.K (labels h)).Homotopy n) := by
  have hs := smaller_trivial h hn n
  exact (Cells.piEquiv (labels h) n).injective.subsingleton

theorem zero_all (hn : Subgroup.normalClosure (Set.range m) = ⊤)
    (n : ℕ) (z : E.filled.Positive n) : (orrMap h hl E).induced n z = 0 := by
  have hs := small_pi h hn (n+1)
  have he : (smallerMap h hl E).induced n z = 0 :=
    Additive.toMul.injective (Subsingleton.elim _ _)
  rw [factor,Shape.Map.induced_comp,he,map_zero]

theorem theta_zero (hn : Subgroup.normalClosure (Set.range m) = ⊤)
    (z : E.filled.Positive 1) : theta h hl E z = 0 := zero_all h hl E hn 1 z

end Realization

namespace Wirtinger

variable {β : Type} [Finite β] [LinearOrder α] [Finite α] (D : Wirtinger α β)

def universalExterior : Based D.m D.longitude :=
  Cells.Exterior.universal _ _ D.peripheral

def theta (h : D.Vanishing) (E : Based D.m D.longitude) (z : E.filled.Positive 1) :=
  Realization.theta (D.nilIso h) (D.trivial_longitude h) E z

theorem theta_zero (h : D.Vanishing) (E : Based D.m D.longitude) (z : E.filled.Positive 1) :
    D.theta h E z = 0 :=
  Realization.theta_zero _ _ _ D.normally _

end Wirtinger

/-- No geometric equivalence or choice of a particular fundamental class
is needed for the zero computation in this combinatorial model. -/
theorem Diagram.orr_vanishes [LinearOrder α] [Finite α] (D : Diagram α)
    (h : D.presentation.Vanishing) (E : Based D.presentation.m D.presentation.longitude)
    (z : E.filled.Positive 1) : D.presentation.theta h E z = 0 :=
  D.presentation.theta_zero h E z

end Parafree.Pro.Homology.Orr

end

/-!
## Classifying maps from the fundamental group of a reduced simplicial set
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Edge

open Cells

variable {X Y : Shape} {k m n : ℕ} {f g : ℕ → ℕ} {i j : ℕ} {G : Type} [Group G]

abbrev Fundamental (X : Shape) := ModB X.Loops 0

def loop (x : X.obj 1) : Fundamental X := q (X.letter x)

def side (i j k : ℕ) := if k = 0 then i else j

theorem side_valid (hi : i ≤ j) (hj : j ≤ n) : Valid 1 n (side i j) := by
  constructor
  · intro a b hab
    unfold side
    split_ifs <;> omega
  · exact hj

def seg (x : X.obj n) (hi : i ≤ j) (hj : j ≤ n) : Fundamental X :=
  loop (X.pull (side i j) (side_valid hi hj) x)

theorem degenerate (x : X.obj 0) : loop (X.duplicate x) = 1 := by
  rw [loop,X.erase,map_one]

theorem loop_same (x : X.obj n) (hi : i ≤ n) : seg x (le_refl i) hi = 1 := by
  have hf : Valid 0 n (fun _ => i) := ⟨monotone_const,hi⟩
  have he : X.pull _ (side_valid (le_refl i) hi) x =
      X.duplicate (X.pull _ hf x) := by
    rw [Shape.duplicate,X.trans]
    apply X.congr
    intro k _
    simp [side]
  rw [seg,he,degenerate]

theorem triangle (x : X.obj 2) :
    seg x (show 0 ≤ 1 by decide) (by decide) * seg x (show 1 ≤ 2 by decide) le_rfl =
      seg x (show 0 ≤ 2 by decide) le_rfl := by
  have he (r : ℕ) :
      q (d r (X.letter x)) = loop (X.pull _ (Shape.lead₀ (skip_valid 0 r)) x) *
        (loop (X.pull _ (Shape.lead₁ (skip_valid 0 r)) x))⁻¹ := by
    unfold d
    have hn := X.universal.natural (skip_valid 0 r) x
    change res 0 (skip r) (X.letter x) = X.letter _ * (X.letter _)⁻¹ at hn
    rw [hn,map_mul,map_inv]
    rfl
  have h := endpoints (X.letter x)
  rw [he 0,he 1] at h
  have ha (r l : ℕ) (hl : l ≤ 1) (hr : r ≤ 1) (h' : l ≤ skip r 0 + 1) :
      loop (X.pull _ (Shape.lead_valid (skip_valid 0 r) hl) x) =
        seg x h' (show skip r 0 + 1 ≤ 2 by unfold skip; split <;> omega) := by
    apply congrArg loop
    apply X.congr
    intro u hu
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> rfl
  have hu : loop (X.pull _ (Shape.lead₀ (skip_valid 0 0)) x) =
      seg x (show 0 ≤ 2 by decide) le_rfl := ha 0 0 (by decide) (by decide) (by decide)
  have hv : loop (X.pull _ (Shape.lead₁ (skip_valid 0 0)) x) =
      seg x (show 1 ≤ 2 by decide) le_rfl := ha 0 1 le_rfl (by decide) (by decide)
  have hw : loop (X.pull _ (Shape.lead₀ (skip_valid 0 1)) x) =
      seg x (show 0 ≤ 1 by decide) (by decide) := ha 1 0 (by decide) le_rfl (by decide)
  have hz : loop (X.pull _ (Shape.lead₁ (skip_valid 0 1)) x) = 1 := by
    rw [ha 1 1 le_rfl le_rfl (by decide)]
    exact loop_same _ _
  rw [hu,hv,hw,hz,inv_one,mul_one] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

theorem seg_pull (x : X.obj n) (hf : Valid m n f) (hi : i ≤ j) (hj : j ≤ m) :
    seg (X.pull _ hf x) hi hj = seg x (hf.1 hi) (hf.le hj) := by
  rw [seg,X.trans,seg]
  apply congrArg loop
  apply X.congr
  intro u _
  simp only [Function.comp_apply,side]
  split <;> rfl

theorem along (x : X.obj n) (hi : k ≤ i) (hj : i ≤ j) (hn : j ≤ n) :
    seg x hi (hj.trans hn) * seg x hj hn = seg x (hi.trans hj) hn := by
  let v : ℕ → ℕ := fun r => if r = 0 then k else if r = 1 then i else j
  have hv : Valid 2 n v := by
    constructor
    · intro a b hab
      unfold v
      split_ifs <;> omega
    · exact hn
  have he := triangle (X.pull v hv x)
  rw [seg_pull,seg_pull,seg_pull] at he
  exact he

def position (x : X.obj n) (i : ℕ) := seg x (Nat.zero_le (min i n)) (min_le_right i n)

theorem position_at (x : X.obj n) (hi : i ≤ n) :
    position x i = seg x (Nat.zero_le i) hi := by
  unfold position
  simp only [min_eq_left hi]

theorem position_pull (x : X.obj n) (hf : Valid m n f) (hi : i ≤ m) :
    position (X.pull f hf x) i = (position x (f 0))⁻¹ * position x (f i) := by
  rw [position_at _ hi,seg_pull,position_at _ (hf.le (Nat.zero_le _)),
    position_at _ (hf.le hi),eq_inv_mul_iff_mul_eq]
  exact along _ _ _ _

def classify (t : Fundamental X →* G) : Shape.Map X (nerve G) where
  atLevel n x := bar n (t ∘ position x)
  natural {m n} {f} hf x := by
    rw [pull_bar hf]
    apply tuple_eq
    intro i hi
    rw [bar_at _ hi,bar_at _ hi]
    simp only [Function.comp_apply,position_pull x hf (Nat.zero_le m),position_pull x hf hi,
      inv_mul_cancel,map_one,inv_one,one_mul,map_mul,map_inv]

theorem classify_position (t : Fundamental X →* G) (x : X.obj n) (hi : i ≤ n) :
    ((classify t).atLevel n x : Tuple G n).val i = t (seg x (Nat.zero_le i) hi) := by
  change (bar n (t ∘ position x)).val i = _
  rw [bar_at _ hi,Function.comp_apply,Function.comp_apply,position_at _ hi,
    position_at _ (Nat.zero_le n),loop_same,map_one,inv_one,one_mul]

end Edge

end Parafree.Pro.Homology.Kan

end

/-!
## The classifying map on a boundary torus from its two edge classes
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Edge

open Cells

variable {X Y : Shape} {k m n : ℕ} {f g : ℕ → ℕ} {i j : ℕ} {G : Type} [Group G]

variable {α : Type} (A : Attaching α circle X)

def flag (u : ℕ) : Circle 1 := arc (step_valid 1 (if u = 0 then 2 else 1))

theorem flag_one {u : ℕ} (h : u ≤ 1) : (flag u).val 1 = u := by
  rw [flag,arc_at _ le_rfl]
  simp only [step]
  split_ifs <;> omega

theorem flag_eq (x : Circle 1) : x = flag (x.val 1) := by
  apply circle_ext
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [x.property.2.1,(flag _).property.2.1]
  · rw [flag_one x.property.1.2]

theorem cut_side (c : Circle n) (hi : i ≤ j) (hj : j ≤ n) :
    circle.pull _ (side_valid hi hj) c = flag (c.val j - c.val i) := by
  rw [flag_eq (circle.pull _ (side_valid hi hj) c : Circle 1),
    pull_circle _ _ le_rfl]
  rfl

def slope (a : α) (u v : ℕ) : Fundamental X :=
  loop (A.boundary a (flag u) (flag v))

abbrev meridian (a : α) := slope A a 1 0
abbrev longitude (a : α) := slope A a 0 1

theorem slope_zero (a : α) : slope A a 0 0 = 1 := by
  let c : Circle 0 := arc (step_valid 0 0)
  have he : circle.pull (dup 0) (dup_valid (show 0 ≤ 0 by decide)) c = flag 0 := by
    rw [flag_eq (circle.pull _ (dup_valid (show 0 ≤ 0 by decide)) c : Circle 1),
      pull_circle _ _ le_rfl]
    rfl
  have hh := degenerate (A.boundary a c c)
  erw [Shape.duplicate,A.natural (dup_valid (show 0 ≤ 0 by decide)) a c c,he] at hh
  exact hh

theorem side_slope (a : α) (x y : Circle n) (hi : i ≤ j) (hj : j ≤ n) :
    seg (A.boundary a x y) hi hj =
      slope A a (x.val j - x.val i) (y.val j - y.val i) := by
  erw [seg,A.natural (side_valid hi hj) a x y,cut_side x hi hj,cut_side y hi hj]
  rfl

theorem slope_diag (a : α) : slope A a 1 1 = meridian A a * longitude A a := by
  let x := arc (step_valid 2 1)
  let y := arc (step_valid 2 2)
  have he := triangle (A.boundary a x y)
  rw [side_slope,side_slope,side_slope] at he
  exact he.symm

theorem commute (a : α) : Commute (meridian A a) (longitude A a) := by
  let x := arc (step_valid 2 1)
  let y := arc (step_valid 2 2)
  have he := triangle (A.boundary a y x)
  rw [side_slope,side_slope,side_slope] at he
  have hh : longitude A a * meridian A a = slope A a 1 1 := he
  exact (slope_diag A a).symm.trans hh.symm

theorem slope_eval (a : α) {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) :
    slope A a u v = (meridian A a)^u * (longitude A a)^v := by
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl <;>
      simp only [pow_zero,pow_one,one_mul,mul_one,slope_zero,slope_diag]

theorem on_torus (t : Fundamental X →* G) (a : α) (x y : Circle n) :
    (classify t).atLevel n (A.boundary a x y) = torus (t (meridian A a)) (t (longitude A a)) x y := by
  apply tuple_eq
  intro i hi
  rw [classify_position _ _ hi,side_slope,x.property.2.1,y.property.2.1,Nat.sub_zero,
    Nat.sub_zero,slope_eval A a (x.property.1.le hi) (y.property.1.le hi),
    map_mul,map_pow,map_pow,torus_at _ _ _ _ hi]

def exterior (h : X.Reduced) : Cells.Exterior α (Fundamental X) (meridian A) (longitude A) where
  body := X
  based := h
  filling := A
  classify := classify (MonoidHom.id _)
  peripheral i x y := on_torus A (MonoidHom.id _) i x y

def based {m l : α → G} (h : X.Reduced) (t : Fundamental X →* G)
    (hm : ∀ a, t (meridian A a) = m a) (hl : ∀ a, t (longitude A a) = l a) :
    Cells.Exterior α G m l where
  body := X
  based := h
  filling := A
  classify := classify t
  peripheral i x y := by rw [on_torus,hm,hl]

end Edge

end Parafree.Pro.Homology.Kan

end

/-!
## The universal peripheral filling and the class of any based representative
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Kan

namespace Wirtinger

variable {α β : Type} (D : Wirtinger α β)
    (E : Based D.m D.longitude)

/-- Every based labeled exterior maps to the universal one. On the
attached solid tori this is the identity in both coordinates. -/
def universalData : Cells.Attaching.Data E.filling D.universalExterior.filled where
  onBase := D.universalExterior.filling.base.comp E.classify
  onDisk {_} i {_} hf y := D.universalExterior.filling.disk i hf y
  natural i hf hg y := D.universalExterior.filling.pull_disk i hf hg y
  boundary {_} i {_} hf h y := by
    rw [Cells.Attaching.disk_boundary _ _ _ _ h]
    change Sum.inl (Cells.torus _ _ _ _) = Sum.inl (E.classify.atLevel _
      (E.filling.boundary i (Cells.rim hf) y))
    erw [E.peripheral i (Cells.rim hf) y]
    rfl

def universalMap : Shape.Map E.filled D.universalExterior.filled := (D.universalData E).glue

variable [LinearOrder α] [Finite α]

theorem universal_factor (h : D.Vanishing) :
    Realization.orrMap (D.nilIso h) (D.trivial_longitude h) E =
      (Realization.orrMap (D.nilIso h) (D.trivial_longitude h) D.universalExterior).comp
        (D.universalMap E) := by
  symm
  apply Cells.Attaching.Data.unique
  · intro j x
    rfl
  · intro j i u y
    change (Realization.orrMap (D.nilIso h) (D.trivial_longitude h)
      D.universalExterior).atLevel j
      ((D.universalData E).glue.atLevel j (E.filling.disk i u.property.1 y)) =
        Cells.diskCell (Cells.canonical α) i u.property.1
    rw [Cells.Attaching.Data.on_simplex]
    exact D.universalExterior.on_solid (linkMap (D.nilIso h))
      (μ := Cells.canonical α) (fun i => link_meridian (D.nilIso h) (FreeGroup.of i))
      (fun i => congrArg Subtype.val (Orr.longitude (D.nilIso h) (D.trivial_longitude h i))) i u.property.1 y

def universalClass (h : D.Vanishing) :
    D.universalExterior.filled.Positive 1 →+ (Cells.orr α).Positive 1 :=
  (Realization.orrMap (D.nilIso h) (D.trivial_longitude h) D.universalExterior).induced 1

theorem computed_by (h : D.Vanishing) (z : E.filled.Positive 1) :
    D.theta h E z = D.universalClass h ((D.universalMap E).induced 1 z) := by
  rw [theta,Realization.theta,D.universal_factor E h,Shape.Map.induced_comp]
  rfl

theorem universal_zero [Finite β] (h : D.Vanishing) : D.universalClass h = 0 := by
  apply AddMonoidHom.ext
  exact D.theta_zero h D.universalExterior

end Wirtinger

namespace Diagram

variable {α : Type} [LinearOrder α] [Finite α] (D : Diagram α)

theorem universal_orr (h : D.presentation.Vanishing) :
    D.presentation.universalClass h = 0 := D.presentation.universal_zero h

variable {X : Shape} (hX : X.Reduced) (T : Cells.Attaching α Cells.circle X)
    (f : Edge.Fundamental X →* D.presentation.GroupOf)
    (hm : ∀ i, f (Edge.meridian T i) = D.presentation.m (FreeGroup.of i))
    (hl : ∀ i, f (Edge.longitude T i) = D.presentation.longitude i)

/-- Only the two edge values per component are used to specify the
classifying map at the boundary. All other boundary values are derived. -/
def withEdges : Based D.presentation.m D.presentation.longitude :=
  Edge.based T hX f hm hl

def invariant (h : D.presentation.Vanishing) (z : T.space.Positive 1) :
    (Cells.orr α).Positive 1 :=
  D.presentation.theta h (D.withEdges hX T f hm hl) z

theorem invariant_zero (h : D.presentation.Vanishing) (z : T.space.Positive 1) :
    D.invariant hX T f hm hl h z = 0 := by
  exact D.orr_vanishes h (D.withEdges hX T f hm hl) z

end Diagram

end Parafree.Pro.Homology.Orr

end
