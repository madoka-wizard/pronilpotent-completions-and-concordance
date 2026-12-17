module

public import Parafree.HmlActualCone
public import Parafree.HmlLinkClass
public import Parafree.HmlLinkHomotopy
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The nerve represents homomorphisms out of the fundamental group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Edge

open Cells Bouquet

variable {X : Shape} {G : Type} [Group G] {n i : ℕ}

def fundamentalIso (X : Shape) : X.Homotopy 0 ≃* Fundamental X :=
  MulEquiv.ofBijective (PiSub X.Loops 0).subtype ⟨Subtype.val_injective,by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (B X.Loops 0) x
    exact ⟨cls ⟨g,Subgroup.mem_top _⟩,rfl⟩⟩

def classifyBack (u : Shape.Map X (nerve G)) : Fundamental X →* G :=
  (piBase G).symm.toMonoidHom.comp ((u.loops.pi 0).comp (fundamentalIso X).symm.toMonoidHom)

theorem read_edge (u : Shape.Map X (nerve G)) (x : X.obj 1) :
    classifyBack u (loop x) = (u.atLevel 1 x : Tuple G 1).val 1 := by
  let v : Tuple G 1 := u.atLevel 1 x
  let a := cls (X := X.Loops) (n := 0) ⟨X.letter x,Subgroup.mem_top _⟩
  have he : loop x = fundamentalIso X a := rfl
  change (piBase G).symm (u.loops.pi 0 ((fundamentalIso X).symm (loop x))) = v.val 1
  rw [he,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_eq]
  apply (barIso G 0).injective
  change _ = (barIso G 0) ((barIso G 0).symm (BarSpace.fundamental G (v.val 1)))
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change q ((compare (BarSpace.none G)).map 0
    ((toEmpty G).loops.map 0 (u.loops.map 0 (X.letter x)))) =
      q (point (BarSpace.none G) 0 (v.val 1))
  rw [Shape.Map.loops_letter,Shape.Map.loops_letter,compare_letter]
  apply congrArg q
  change path (BarSpace.none G) 0 (v.val ∘ Nat.succ) = _
  apply path_eq
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj]
  rfl

theorem read_position (u : Shape.Map X (nerve G)) (x : X.obj n) (hi : i ≤ n) :
    classifyBack u (seg x (Nat.zero_le i) hi) = (u.atLevel n x : Tuple G n).val i := by
  rw [seg,read_edge,u.natural]
  let v : Tuple G n := u.atLevel n x
  change (bar 1 (v.val ∘ side 0 i)).val 1 = v.val i
  rw [bar_at _ le_rfl]
  change (v.val 0)⁻¹ * v.val i = _
  rw [v.property.1,inv_one,one_mul]

theorem seg_self (x : X.obj 1) : seg x (Nat.zero_le 1) le_rfl = loop x := by
  apply congrArg loop
  exact (X.congr (g := id) (fun j hj => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl) x).trans (X.ident _)

theorem class_back (u : Shape.Map X (nerve G)) : classify (classifyBack u) = u := by
  apply Shape.Map.ext
  intro n x
  exact tuple_eq fun i hi => (classify_position _ _ hi).trans (read_position u x hi)

theorem back_class (t : Fundamental X →* G) : classifyBack (classify t) = t := by
  let b := classifyBack (classify t)
  have he : b.comp q = t.comp q := by
    apply FreeGroup.ext_hom
    intro x
    rw [← X.letter_of]
    change classifyBack (classify t) (loop x.val) = t (loop x.val)
    rw [read_edge,classify_position _ _ le_rfl,seg_self]
  apply MonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (B X.Loops 0) x
  exact DFunLike.congr_fun he g

def equivalence (X : Shape) (G : Type) [Group G] :
    (Fundamental X →* G) ≃ Shape.Map X (nerve G) :=
  ⟨classify,classifyBack,back_class,class_back⟩

end Edge

end Parafree.Pro.Homology.Kan

end

/-!
## Simple connectivity after meridian filling implies normal generation
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Edge

open Cells

variable {α G : Type} [Group G] {X : Shape} (T : Attaching α circle X)

theorem hom_ext {t u : Fundamental X →* G} (h : ∀ x : X.obj 1, t (loop x) = u (loop x)) :
    t = u := by
  have he : t.comp q = u.comp q := by
    apply FreeGroup.ext_hom
    intro x
    rw [← X.letter_of]
    exact h _
  apply MonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (B X.Loops 0) x
  exact DFunLike.congr_fun he g

/-- Fill the meridian disk when the meridian is killed. On each solid
torus the extension only uses the longitude variable. -/
def longitudinal (t : Fundamental X →* G) (ht : ∀ i, t (meridian T i) = 1) :
    Attaching.Data T (nerve G) where
  onBase := classify t
  onDisk {_} i {_} _ y := edge (t (longitude T i)) y
  natural i _ hg y := edge_natural _ y hg
  boundary {_} i {_} hf _ y := by
    erw [on_torus,ht,torus,edge]
    apply bar_eq
    intro j _
    rw [one_pow,one_mul]

theorem kills (hs : Subsingleton (T.space.Homotopy 0)) (t : Fundamental X →* G)
    (ht : ∀ i, t (meridian T i) = 1) : t = 1 := by
  let u := (longitudinal T t ht).glue
  have : Subsingleton (Fundamental T.space) := (fundamentalIso T.space).surjective.subsingleton
  apply hom_ext
  intro x
  change t (loop x) = 1
  have he := read_edge u (T.base.atLevel 1 x)
  rw [Subsingleton.elim (loop _) 1,map_one] at he
  change 1 = ((classify t).atLevel 1 x : Tuple G 1).val 1 at he
  rw [classify_position _ _ le_rfl,seg_self] at he
  exact he.symm

abbrev generators : FreeGroup α →* Fundamental X := FreeGroup.lift (meridian T)

theorem generator (i : α) : generators T (FreeGroup.of i) = meridian T i :=
  FreeGroup.lift_apply_of

theorem normal (hs : Subsingleton (T.space.Homotopy 0)) :
    Subgroup.normalClosure (Set.range (generators T)) = ⊤ := by
  let N := Subgroup.normalClosure (Set.range (generators T))
  have h : QuotientGroup.mk' N = 1 := kills T hs _ fun i =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨_,generator T i⟩)
  apply top_unique
  intro x _
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h x)

theorem full (hs : Subsingleton (T.space.Homotopy 0)) : Acyclic.Full (generators T) := by
  let a := (Abelianization.of (G := Fundamental X)).comp (generators T)
  let k := (QuotientGroup.mk' a.range).comp Abelianization.of
  have h : k = 1 := by
    apply kills T hs
    intro i
    exact (QuotientGroup.eq_one_iff _).mpr ⟨FreeGroup.of i,congrArg Abelianization.of (generator T i)⟩
  intro x
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h x)

end Edge

end Parafree.Pro.Homology.Kan

end

/-!
## The geometric hypotheses on the Orr map force the peripheral labels
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Kan Kan.Cells Kan.Edge

namespace Geometric

variable {α : Type} {X : Shape} {T : Attaching α circle X}
    {u : Shape.Map T.space (Cells.orr α)} {a : Shape.Map X (nerve (P α))}

/-- The two formulas for the standard map in the Orr construction. No conditions on
the homomorphism of fundamental groups are included here. -/
structure Standard (T : Attaching α circle X) (u : Shape.Map T.space (Cells.orr α))
    (a : Shape.Map X (nerve (P α))) : Prop where
  exterior (n : ℕ) (x : X.obj n) : u.atLevel n (T.base.atLevel n x) = Sum.inl (a.atLevel n x)
  solid (n : ℕ) (i : α) {f : ℕ → ℕ} (hf : Valid n 2 f) (y : Circle n) :
    u.atLevel n (T.disk i hf y) = diskCell (canonical α) i hf

variable (h : Standard T u a)

include h

theorem boundary (i : α) {f : ℕ → ℕ} (hf : Valid 1 2 f) (y : Circle 1) :
    a.atLevel 1 (T.boundary i (rim hf) y) = Cells.edge (canonical α i) (rim hf) := by
  have hn : ¬Full 1 f := by
    rintro ⟨h₀,h₁,j,hj,h'⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> omega
  have hv := h.solid 1 i hf y
  erw [T.disk_boundary _ _ _ hn,Cells.disk_boundary _ _ hn] at hv
  exact Sum.inl.inj ((h.exterior _ _).symm.trans hv)

theorem marked (i : α) : classifyBack a (meridian T i) = canonical α i := by
  let hf : Valid 1 2 (skip 1) := skip_valid 1 1
  have he : rim hf = flag 1 := by rw [flag_eq (rim hf),rim_at _ le_rfl];rfl
  have hb := boundary h i hf (flag 0)
  rw [he] at hb
  rw [meridian,slope,read_edge,hb,edge_at _ _ le_rfl,flag_one le_rfl,pow_one]

theorem killed (i : α) : classifyBack a (Edge.longitude T i) = 1 := by
  let hf : Valid 1 2 (skip 2) := skip_valid 1 2
  have he : rim hf = flag 0 := by rw [flag_eq (rim hf),rim_at _ le_rfl];rfl
  have hb := boundary h i hf (flag 1)
  rw [he] at hb
  rw [Edge.longitude,slope,read_edge,hb,edge_at _ _ le_rfl,flag_one (Nat.zero_le _),pow_zero]

theorem extends_unit : (classifyBack a).comp (generators T) = unit _ := by
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply,generator,marked h]
  rfl

variable (hs : Subsingleton (T.space.Homotopy 0))

include hs

theorem common : Stages (generators T) := (Edge.full T hs).quotients (classifyBack a)
  (fun x => DFunLike.congr_fun (extends_unit h) x)

theorem forced : linkMap (common h hs) = classifyBack a := by
  apply MonoidHom.ext
  intro x
  apply coord_ext
  intro n
  have he : (proj _ n).comp (linkMap (common h hs)) = (proj _ n).comp (classifyBack a) :=
    (Edge.full T hs).nil_ext (fun g => by
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,link_meridian]
      exact congrArg (proj _ n) (DFunLike.congr_fun (extends_unit h) g).symm)
      (nil_stage _ _)
  exact DFunLike.congr_fun he x

theorem deep (i : α) (n : ℕ) : Edge.longitude T i ∈ lowerCentral (Fundamental X) n := by
  have hx : Edge.longitude T i ∈ (linkMap (common h hs)).ker := by
    rw [forced h hs]
    exact killed h i
  rw [link_kernel] at hx
  exact Subgroup.mem_iInf.mp hx n

end Geometric

end Parafree.Pro.Homology.Orr

end

/-!
## Every standard Orr map for a simply connected filling is null in the loop model
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr

open Kan Kan.Cells Kan.Edge Kan.Contraction CategoryTheory

namespace Geometric

variable {α : Type} {X : Shape} {T : Attaching α circle X}
    {u : Shape.Map T.space (Cells.orr α)} {a : Shape.Map X (nerve (P α))}

def body (T : Attaching α circle X) (hx : X.Reduced) :
    Based (generators T) (Edge.longitude T) :=
  Edge.based T hx (MonoidHom.id _) (fun i => (generator T i).symm) (fun _ => rfl)

theorem read_id {n : ℕ} (x : X.obj n) (i : ℕ) (hi : i ≤ n) :
    ((classify (MonoidHom.id (Fundamental X))).atLevel n x : Tuple _ n).val i =
      seg x (Nat.zero_le i) hi := classify_position _ _ hi

variable (h : Standard T u a) (hs : Subsingleton (T.space.Homotopy 0)) (hx : X.Reduced)

include h hs hx

theorem reconstruction : u =
    Realization.orrMap (common h hs) (deep h hs) (body T hx) := by
  apply Attaching.Data.unique
  · intro j x
    rw [h.exterior]
    change Sum.inl (a.atLevel j x) = Sum.inl
      ((Cells.map (linkMap (common h hs))).atLevel j
        ((classify (MonoidHom.id (Fundamental X))).atLevel j x))
    apply congrArg Sum.inl
    rw [forced h hs]
    apply tuple_eq
    intro i hi
    let y : Tuple (Fundamental X) j := (classify (MonoidHom.id _)).atLevel j x
    change (a.atLevel j x : Tuple _ j).val i = (Cells.bar j (classifyBack a ∘ y.val)).val i
    rw [bar_at _ hi,Function.comp_apply,Function.comp_apply,y.property.1,map_one,
      inv_one,one_mul,← read_position a x hi]
    exact congrArg (classifyBack a) (read_id x i hi).symm
  · exact fun j i t y => h.solid j i t.property.1 y

variable [Finite α] [Group.FG (Fundamental X)]

/-- No diagram, presentation, or assumptions about Milnor invariants,
the nilpotent quotients or the two peripheral classes are required for
this implication from the two formulas for the representing map. -/
theorem nullhomotopy : Nonempty (SimplicialObject.Homotopy
    (zeroMap T.space.Loops (Cells.orr α).Loops) u.loops.asNat) := by
  rw [reconstruction h hs hx]
  exact Realization.nullhomotopy (common h hs) (deep h hs) (body T hx) (Edge.normal T hs)

theorem zero_all (n : ℕ) : u.induced n = 0 := by
  rw [reconstruction h hs hx]
  exact AddMonoidHom.ext (Realization.zero_all (common h hs) (deep h hs) (body T hx) (Edge.normal T hs) n)

theorem zero (z : T.space.Positive 1) : u.induced 1 z = 0 := by
  rw [zero_all h hs hx]
  rfl

end Geometric

end Parafree.Pro.Homology.Orr

end
