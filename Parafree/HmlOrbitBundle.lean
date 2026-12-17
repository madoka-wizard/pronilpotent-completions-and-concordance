module

public import Parafree.TwinFinite
public import Parafree.FactorRetract
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Equivariant representatives of cosets of the opposite free factor
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

/-- No element of one associated subgroup fixes a left coset of the other,
except for the identity. -/
theorem orbit_free (s : Bool) {x y : T.P.B} (hx : x ∈ T.J s) (hy : y ∈ T.J s)
    (q : T.P.B ⧸ T.J (!s)) (he : x • q = y • q) : x = y := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  have hh := QuotientGroup.eq.mp
    (show (QuotientGroup.mk (y*b) : T.P.B ⧸ T.J (!s)) = QuotientGroup.mk (x*b) from he.symm)
  have hc : b⁻¹ * (y⁻¹*x) * (b⁻¹)⁻¹ ∈ T.J (!s) := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using hh
  exact (inv_mul_eq_one.mp
    (T.separated s _ _ ((T.J s).mul_mem ((T.J s).inv_mem hy) hx) hc)).symm

abbrev Places := T.P.B ⧸ T.J true

structure SectionData where
  r : T.Places → T.P.B
  root : r (start (T.J true)) = 1
  repr : ∀ q, QuotientGroup.mk (r q) = q
  act : ∀ a ∈ T.J false, ∀ q, r (a • q) = a * r q

theorem section_exists : Nonempty T.SectionData := by
  let nodes (x : T.Places) := {y | T.orbit false y x}
  have hn (x : T.Places) : (nodes x).Nonempty :=
    ⟨x,1,(T.J false).one_mem,one_smul _ _⟩
  let root (x : T.Places) := (hn x).choose
  have hr (a : T.P.B) (ha : a ∈ T.J false) (x : T.Places) :
      root (a • x) = root x := by
    have hh : nodes (a • x) = nodes x := Set.ext fun y => T.orbit_invariant false y a ha x
    unfold root
    congr 1
  have ho (x : T.Places) : T.orbit false (root x) x := (hn x).choose_spec
  choose v hv hv' using ho
  have hact (a : T.P.B) (ha : a ∈ T.J false) (x : T.Places) :
      v (a • x) = a * v x := by
    apply T.orbit_free false (hv _) ((T.J false).mul_mem ha (hv _)) (root (a • x))
    rw [hv',hr _ ha,mul_smul,hv']
  let r (x : T.Places) := v x * Quotient.out (root x)
  have hp (x : T.Places) : QuotientGroup.mk (r x) = x := by
    change v x • (QuotientGroup.mk (Quotient.out (root x)) : T.Places) = x
    rw [show (QuotientGroup.mk (Quotient.out (root x)) : T.Places) = root x from
      Quotient.out_eq' _,hv']
  let o := start (T.J true)
  have hu : r o ∈ T.J true := by
    have h := QuotientGroup.eq.mp (hp o).symm
    change (1 : T.P.B)⁻¹ * r o ∈ T.J true at h
    simpa using h
  refine ⟨⟨fun x => r x * (r o)⁻¹,mul_inv_cancel _,?_,?_⟩⟩
  · intro q
    refine Eq.trans ?_ (hp q)
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact (T.J true).inv_mem hu
  intro a ha q
  simp only [r,hact _ ha,hr _ ha,mul_assoc]

variable {T}

namespace SectionData

variable (R : T.SectionData)

def leg (x : T.P.B) (z : T.Places) := (R.r z)⁻¹ * (x * R.r (x⁻¹ • z))

theorem mem (x : T.P.B) (z : T.Places) : R.leg x z ∈ T.J true := by
  apply QuotientGroup.eq.mp
  change (QuotientGroup.mk (R.r z) : T.Places) = x •
    (QuotientGroup.mk (R.r (x⁻¹ • z)) : T.Places)
  rw [R.repr,R.repr,smul_inv_smul]

theorem idle {x : T.P.B} (hx : x ∈ T.J false) (z : T.Places) :
    R.leg x z = 1 := by
  rw [leg,R.act x⁻¹ ((T.J false).inv_mem hx),mul_inv_cancel_left,inv_mul_cancel]

theorem home {x : T.P.B} (hx : x ∈ T.J true) :
    R.leg x (start (T.J true)) = x := by
  rw [leg,show x⁻¹ • start (T.J true) = start (T.J true) from
    Fractions.start_fixed _ ⟨_,(T.J true).inv_mem hx⟩,R.root,inv_one,one_mul,mul_one]

theorem pair (x y : T.P.B) (z : T.Places) :
    R.leg (x*y) z = R.leg x z * R.leg y (x⁻¹ • z) := by
  simp only [leg,mul_inv_rev,mul_smul,mul_assoc,mul_inv_cancel_left]

end SectionData

end Parafree.Coherence.Twin

end

/-!
## Preserving finitely many distinct cosets in a finite quotient of the HNN group
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

namespace SectionData

variable {T} (R : T.SectionData) {F : Stage G} {J : Subgroup G}

def Over (F : Stage G) (z : T.Places) (q : G ⧸ J) : Prop :=
  ∃ g : G, QuotientGroup.mk g = q ∧ ∃ a ∈ T.J true,
    F.π g = F.π (T.P.i (R.r z * a))

theorem base (F : Stage G) (J : Subgroup G) :
    R.Over F (start (T.J true)) (start J) :=
  ⟨1,rfl,1,(T.J true).one_mem,by simp only [R.root,one_mul,map_one]⟩

theorem over_move {z : T.Places} {q : G ⧸ J} (h : R.Over F z q) (x : T.P.B) :
    R.Over F (x • z) (T.P.i x • q) := by
  obtain ⟨g,rfl,a,ha,e⟩ := h
  have he : x * R.r z = R.r (x • z) * R.leg x (x • z) := by
    rw [leg,inv_smul_smul,mul_inv_cancel_left]
  refine ⟨T.P.i x * g,rfl,R.leg x (x • z) * a,(T.J true).mul_mem (R.mem _ _) ha,?_⟩
  rw [map_mul,e,← map_mul,← map_mul,← mul_assoc,he,mul_assoc]

def Distinct (F : Stage G) (E : Set T.Places) : Prop :=
  ∀ z ∈ E, ∀ w ∈ E, z ≠ w → ∀ a ∈ T.J true,
    F.π (T.P.i ((R.r z)⁻¹ * R.r w)) ≠ F.π (T.P.i a)

theorem finite_test {E : Set T.Places} (hE : E.Finite) :
    ∃ F : Stage G, R.Distinct F E := by
  apply Stage.Eventually.get
  unfold Distinct
  apply Stage.Eventually.all_set hE
  intro z _
  apply Stage.Eventually.all_set hE
  intro w _
  by_cases hn : z = w
  · exact Stage.Eventually.always (fun _ h => (h hn).elim)
  have he : (R.r z)⁻¹ * R.r w ∉ T.J true := by
    intro h
    exact hn ((R.repr z).symm.trans ((QuotientGroup.eq.mpr h).trans (R.repr w)))
  obtain ⟨Q,hQ,hf,π,hπ⟩ := T.separate_subgroup true he
  let F : Stage G := { Q := Q, group := hQ, finite := hf, π := π }
  exact ⟨F,fun _ h _ a ha e => hπ a ha (h e)⟩

theorem unique {E : Set T.Places} (hE : R.Distinct F E) (hj : J ≤ F.π.ker)
    {z w : T.Places} (hz : z ∈ E) (hw : w ∈ E) {q : G ⧸ J}
    (hu : R.Over F z q) (hv : R.Over F w q) : z = w := by
  obtain ⟨g,rfl,a,ha,he⟩ := hu
  obtain ⟨k,hk,b,hb,hb'⟩ := hv
  have ee := MonoidHom.mem_ker.mp (hj (QuotientGroup.eq.mp hk))
  rw [map_mul,map_inv,inv_mul_eq_one,hb',he] at ee
  let f := F.π.comp T.P.i
  change f (R.r w*b) = f (R.r z*a) at ee
  rw [map_mul,map_mul] at ee
  by_contra hn
  apply hE z hz w hw hn (a*b⁻¹) ((T.J true).mul_mem ha ((T.J true).inv_mem hb))
  change f ((R.r z)⁻¹ * R.r w) = f (a*b⁻¹)
  rw [map_mul,map_inv,map_mul,map_inv,eq_mul_inv_iff_mul_eq.mpr ee]
  simp only [← mul_assoc,inv_mul_cancel,one_mul]

/-- Selection need only agree on the finitely many classes used by the
chosen words. Outside those classes the value is irrelevant. -/
theorem selector {E : Set T.Places} (hE : R.Distinct F E) (hj : J ≤ F.π.ker) :
    ∃ f : G ⧸ J → T.Places, ∀ z ∈ E, ∀ q : G ⧸ J, R.Over F z q → f q = z := by
  have hex (q : G ⧸ J) : ∃ z, ∀ w ∈ E, R.Over F w q → z = w := by
    by_cases h : ∃ z ∈ E, R.Over F z q
    · obtain ⟨z,hz,hz'⟩ := h
      exact ⟨z,fun w hw hw' => R.unique hE hj hz hw hz' hw'⟩
    exact ⟨start _,fun w hw hw' => (h ⟨w,hw,hw'⟩).elim⟩
  choose f hf using hex
  exact ⟨f,fun z hz q => hf q z hz⟩

end SectionData

end Parafree.Coherence.Twin

end

/-!
## A finite list of states suffices for the associated subgroup generators
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

def LocalLaw (p : T.P.B → T.Places → Prop) (E : Set T.Places) : Prop :=
  (∀ z, p 1 z) ∧
  (∀ x y z, p x z → p y (x⁻¹ • z) → p (x*y) z) ∧
  (∀ x z, p x (x • z) → p x⁻¹ z) ∧
  (∀ i, ∀ z ∈ E, p (T.basis false i) z)

theorem LocalLaw.mono {T : Twin G} {p : T.P.B → T.Places → Prop}
    {E F : Set T.Places} (h : T.LocalLaw p F) (e : E ⊆ F) : T.LocalLaw p E :=
  ⟨h.1,h.2.1,h.2.2.1,fun i z hz => h.2.2.2 i z (e hz)⟩

def feasible : Subgroup T.P.B where
  carrier := {x | ∀ z : T.Places, ∃ E : Set T.Places, E.Finite ∧
    ∀ p, T.LocalLaw p E → p x z}
  one_mem' := fun _ => ⟨∅,Set.finite_empty,fun _ h => h.1 _⟩
  mul_mem' := by
    intro x y hx hy z
    obtain ⟨A,hA,hA'⟩ := hx z
    obtain ⟨B,hB,hB'⟩ := hy (x⁻¹ • z)
    refine ⟨A ∪ B,hA.union hB,fun p h => h.2.1 _ _ _
      (hA' p (h.mono Set.subset_union_left)) (hB' p (h.mono Set.subset_union_right))⟩
  inv_mem' := by
    intro x hx z
    obtain ⟨A,hA,hA'⟩ := hx (x • z)
    exact ⟨A,hA,fun p h => h.2.2.1 _ _ (hA' p h)⟩

theorem feasible_all (b : T.P.B) : b ∈ T.feasible := by
  apply T.generates false
  intro i z
  exact ⟨{z},Set.finite_singleton _,fun _ h => h.2.2.2 i z (Set.mem_singleton _)⟩

theorem root_targets :
    ∃ E : Set T.Places, E.Finite ∧ ∀ p, T.LocalLaw p E →
      ∀ i : T.I, p (T.basis true (.inl i)) (start (T.J true)) := by
  choose F hf ht using fun i : T.I =>
    T.feasible_all (T.basis true (.inl i)) (start (T.J true))
  refine ⟨⋃ i, F i,Set.finite_iUnion hf,fun p h i => ?_⟩
  exact ht i p (h.mono (Set.subset_iUnion _ i))

abbrev rightGroup := (T.J true).map T.P.i

abbrev Bundle (J : Subgroup G) := ((G ⧸ J) → ULift.{u} (Cp 2)) ⋊[translate J (ULift.{u} (Cp 2))] G

def flat {J : Subgroup G} (g : G) : Bundle J := ⟨1,g⟩

theorem flat_mul {J : Subgroup G} (x y : G) :
    flat (J := J) (x*y) = flat x * flat y := by
  apply SemidirectProduct.ext
  · funext q
    exact (one_mul (1 : ULift.{u} (Cp 2))).symm
  rfl

structure Lift (J : Subgroup G) where
  val : T.P.B →* Bundle J
  base : ∀ b, (val b).right = T.P.i b

def neutral (J : Subgroup G) : T.Lift J where
  val :=
    { toFun := fun b => flat (T.P.i b)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul,flat_mul] }
  base := fun _ => rfl

theorem check_projection {J : Subgroup G} {f : T.P.B →* Bundle J}
    (h : ∀ i, (f (T.basis false i)).right = T.P.i (T.basis false i)) :
    ∀ b, (f b).right = T.P.i b := by
  let k : T.P.B →* G :=
    { toFun := fun b => (f b).right
      map_one' := by rw [map_one];rfl
      map_mul' := fun a b => by rw [map_mul];rfl }
  exact DFunLike.congr_fun (T.lift_ext false (f := k) (g := T.P.i) h)

variable {T}

theorem Lift.product {J : Subgroup G} (f : T.Lift J) (x y : T.P.B) (q : G ⧸ J) :
    (f.val (x*y)).left q =
      (f.val x).left q * (f.val y).left ((T.P.i x)⁻¹ • q) := by
  rw [map_mul,SemidirectProduct.mul_left,f.base]
  rfl

end Parafree.Coherence.Twin

end

/-!
## Transporting a marked cocycle to one side of the splitting
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

namespace SectionData

variable {T} (R : T.SectionData) {F : Stage G} {J : Subgroup G}
    {d : G → G ⧸ J → ULift.{u} (Cp 2)}

def value (d : G → G ⧸ J → ULift.{u} (Cp 2)) (x : T.P.B) (z : T.Places) (q : G ⧸ J) :=
  d (T.P.i (R.leg x z)) ((T.P.i (R.r z))⁻¹ • q)

theorem value_one (hd : Cocy T.rightGroup d) (z : T.Places) (q : G ⧸ J) :
    R.value d 1 z q = 1 := by
  rw [value,R.idle (T.J false).one_mem,map_one,hd.one]

theorem value_mul (hd : Cocy T.rightGroup d) (x y : T.P.B) (z : T.Places) (q : G ⧸ J) :
    R.value d (x*y) z q =
      R.value d x z q * R.value d y (x⁻¹ • z) ((T.P.i x)⁻¹ • q) := by
  have hh (a : T.P.B) (b : T.Places) : T.P.i (R.leg a b) ∈ T.rightGroup :=
    Subgroup.mem_map.mpr ⟨_,R.mem _ _,rfl⟩
  have he : (T.P.i (R.leg x z))⁻¹ * (T.P.i (R.r z))⁻¹ =
      (T.P.i (R.r (x⁻¹ • z)))⁻¹ * (T.P.i x)⁻¹ := by
    simp only [leg,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
  rw [value,pair,map_mul,hd _ (hh _ _) _ (hh _ _),← mul_smul,he,mul_smul]
  rfl

def Tracks (F : Stage G) (f : T.Lift J) (d : G → G ⧸ J → ULift.{u} (Cp 2))
    (x : T.P.B) (z : T.Places) : Prop :=
  ∀ q : G ⧸ J, R.Over F z q → (f.val x).left q = R.value d x z q

theorem tracks_law (hd : Cocy T.rightGroup d) {E : Set T.Places} {f : T.Lift J}
    (h : ∀ i, ∀ z ∈ E, R.Tracks F f d (T.basis false i) z) :
    T.LocalLaw (R.Tracks F f d) E := by
  refine ⟨?_,?_,?_,h⟩
  · intro z q _
    rw [map_one,R.value_one hd];rfl
  · intro x y z hx hy q hq
    have hu := R.over_move hq x⁻¹
    rw [map_inv] at hu
    rw [f.product,hx q hq,hy _ hu,R.value_mul hd]
  intro x z hh q hq
  have e := R.value_mul hd x x⁻¹ (x • z) (T.P.i x • q)
  have e' := f.product x x⁻¹ (T.P.i x • q)
  rw [mul_inv_cancel,R.value_one hd,inv_smul_smul,inv_smul_smul] at e
  rw [mul_inv_cancel,map_one,inv_smul_smul,hh _ (R.over_move hq x)] at e'
  exact mul_left_cancel (e'.symm.trans e)

theorem realize (hd : Cocy T.rightGroup d) {E : Set T.Places}
    (hE : R.Distinct F E) (hj : J ≤ F.π.ker) :
    ∃ f : T.Lift J, (∀ a : T.P.A, f.val a.val = flat (T.P.i a.val)) ∧
      T.LocalLaw (R.Tracks F f d) E := by
  obtain ⟨v,hv⟩ := R.selector hE hj
  let w (i : T.P.X) : Bundle J :=
    ⟨fun q => R.value d (T.basis false i) (v q) q,T.P.i (T.basis false i)⟩
  let f := T.lift false w
  have hf (i : T.P.X) : f (T.basis false i) = w i := T.lift_basis false w i
  let a : T.Lift J := ⟨f,T.check_projection fun i => by rw [hf]⟩
  refine ⟨a,?_,R.tracks_law hd ?_⟩
  · have he : f.comp T.P.A.subtype = (T.neutral J).val.comp T.P.A.subtype := by
      apply IsFreeGroup.ext_hom
      intro i
      have hj' : T.basis false (.inl i) = ((IsFreeGroup.of i : T.P.A).val) :=
        T.basis_inl false i
      rw [MonoidHom.comp_apply,Subgroup.subtype_apply,← hj',hf]
      apply SemidirectProduct.ext
      · funext q
        change R.value d (T.basis false (.inl i)) (v q) q = 1
        have ha : T.basis false (.inl i) ∈ T.J false :=
          ⟨IsFreeGroup.of i,(T.basis_inl false i).symm⟩
        rw [value,R.idle ha,map_one,hd.one]
      change T.P.i (T.basis false (.inl i)) = T.P.i (IsFreeGroup.of i : T.P.A).val
      rw [hj']
    exact DFunLike.congr_fun he
  intro i z hz q hq
  change (f _).left _ = _
  rw [hf]
  change R.value d (T.basis false i) (v q) q = _
  rw [hv z hz q hq]

end SectionData

end Parafree.Coherence.Twin

end

/-!
## Simultaneous extension from intersections in a fixed finite-index subgroup
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

namespace SectionData

variable {T} (R : T.SectionData) {F : Stage G} {J : Subgroup G}
    {d : G → G ⧸ J → ULift.{u} (Cp 2)}

def agrees (F : Stage G) (f : T.Lift J) (d : G → G ⧸ J → ULift.{u} (Cp 2)) (hd : Cocy T.rightGroup d) :
    Subgroup T.P.B where
  carrier := {x | x ∈ T.J true ∧ R.Tracks F f d x (start (T.J true))}
  one_mem' := ⟨(T.J true).one_mem,by intro q _;rw [map_one,R.value_one hd];rfl⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨(T.J true).mul_mem hx.1 hy.1,?_⟩
    have hu := R.tracks_law (F := F) (E := ∅) (f := f) hd (fun _ _ h => h.elim)
    apply hu.2.1 _ _ _ hx.2
    rw [show x⁻¹ • start (T.J true) = start (T.J true) from
      Fractions.start_fixed _ ⟨_,(T.J true).inv_mem hx.1⟩]
    exact hy.2
  inv_mem' := by
    intro x hx
    refine ⟨(T.J true).inv_mem hx.1,?_⟩
    have hu := R.tracks_law (F := F) (E := ∅) (f := f) hd (fun _ _ h => h.elim)
    apply hu.2.2.1
    rw [show x • start (T.J true) = start (T.J true) from Fractions.start_fixed _ ⟨_,hx.1⟩]
    exact hx.2

end SectionData

def HalfLift (J : Subgroup G) (φ : (T.rightGroup ⊓ J : Subgroup G) →* ULift.{u} (Cp 2)) (f : T.Lift J) : Prop :=
  (∀ a : T.P.A, f.val a.val = flat (T.P.i a.val)) ∧
  ∀ x ∈ T.J true, ∀ h : T.P.i x ∈ T.rightGroup ⊓ J,
    (f.val x).left (start J) = φ ⟨_,h⟩

theorem half_extension :
    ∃ F : Stage G, ∀ J : Subgroup G, J ≤ F.π.ker →
      ∀ φ : (T.rightGroup ⊓ J : Subgroup G) →* ULift.{u} (Cp 2), ∃ f : T.Lift J, T.HalfLift J φ f := by
  obtain ⟨R⟩ := T.section_exists
  obtain ⟨E,hE,hp⟩ := T.root_targets
  obtain ⟨F,hF⟩ := R.finite_test hE
  refine ⟨F,?_⟩
  intro J hj φ
  obtain ⟨w,hw,hw'⟩ := Law.extend φ
  obtain ⟨d,hd,hd',_⟩ := marked_cocycle hw
  obtain ⟨f,hf,hf'⟩ := R.realize hd hF hj
  have ha : T.J true ≤ R.agrees F f d hd := by
    apply T.generates_j true
    intro i
    exact ⟨⟨IsFreeGroup.of i,(T.basis_inl true i).symm⟩,hp _ hf' i⟩
  refine ⟨f,hf,?_⟩
  intro x hx he
  have h := (ha hx).2 (start J) (R.base F J)
  rw [h,SectionData.value,R.home hx,R.root,map_one,inv_one,one_smul,hd' _ he]
  exact hw' ⟨_,he⟩

end Parafree.Coherence.Twin

end

/-!
## Propagating a cocycle over the negative height levels
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {T} {J : Subgroup G}

abbrev tip (T : Twin G) (J : Subgroup G) : Bundle J := flat T.P.t

def rightProjection (J : Subgroup G) : Bundle J →* G where
  toFun := SemidirectProduct.right
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem flat_inv (x : G) : (flat (J := J) x)⁻¹ = flat x⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← flat_mul,mul_inv_cancel]
  rfl

theorem Lift.advance (f : T.Lift J) :
    ∃ k : T.Lift J, ∀ a : T.P.A, k.val a.val = (T.tip J)⁻¹ * f.val (T.P.β a) * T.tip J := by
  let v := T.tip J
  let h := (MulAut.conj v⁻¹).toMonoidHom.comp (f.val.comp T.P.β)
  have he (a : T.P.A) : h a = v⁻¹ * f.val (T.P.β a) * v := by
    change v⁻¹ * f.val (T.P.β a) * (v⁻¹)⁻¹ = _
    rw [inv_inv]
  obtain ⟨k,hk,hk'⟩ := T.P.comp.extend (Bundle J) h
    (fun s => flat (T.P.i s.val))
  have hr : (rightProjection J).comp k = T.P.i := by
    apply T.P.comp.ext
    · intro a
      rw [MonoidHom.comp_apply,hk,he,map_mul,map_mul,map_inv]
      change T.P.t⁻¹ * (f.val _).right * T.P.t = _
      rw [f.base,← T.P.rel,mul_assoc,inv_mul_cancel_right,inv_mul_cancel_left]
    intro a
    rw [MonoidHom.comp_apply,hk']
    rfl
  exact ⟨⟨k,DFunLike.congr_fun hr⟩,fun a => (hk a).trans (he a)⟩

theorem Lift.levels (f : T.Lift J)
    (hf : ∀ a : T.P.A, f.val a.val = flat (T.P.i a.val)) :
    ∃ v : ℤ → T.Lift J, v 0 = f ∧ (∀ n < 0, v n = T.neutral J) ∧
      ∀ n : ℤ, ∀ a : T.P.A, (v n).val (T.P.β a) * T.tip J =
        T.tip J * (v (n+1)).val a.val := by
  choose go hgo using fun x : T.Lift J => x.advance
  let b : ℕ → T.Lift J := fun n => go^[n] f
  have hb (n : ℕ) : b (n+1) = go (b n) := Function.iterate_succ_apply' _ _ _
  let v : ℤ → T.Lift J := fun n => if n < 0 then T.neutral J else b n.toNat
  have hv : v 0 = f := by simp only [v,lt_self_iff_false,if_false];rfl
  have hlo (n : ℤ) (hn : n < 0) : v n = T.neutral J := if_pos hn
  refine ⟨v,hv,hlo,?_⟩
  intro n a
  by_cases hn : n < 0
  · have hh : (v (n+1)).val a.val = flat (T.P.i a.val) := by
      by_cases he : n+1 = 0
      · rw [he,hv,hf]
      rw [hlo _ (by omega)]
      rfl
    rw [hlo n hn,hh]
    change flat (J := J) (T.P.i (T.P.β a)) * flat T.P.t = flat T.P.t * flat (T.P.i a.val)
    rw [← flat_mul,← flat_mul,← T.P.rel,inv_mul_cancel_right]
  have hv' : v (n+1) = go (v n) := by
    simp only [v,if_neg hn,if_neg (by omega : ¬ n+1 < 0),
      show (n+1).toNat = n.toNat+1 by omega,hb]
  rw [hv',hgo,mul_assoc (T.tip J)⁻¹,mul_inv_cancel_left]

structure Character (T : Twin G) where
  val : G →* Multiplicative ℤ
  stable : (val T.P.t).toAdd = 1
  base : ∀ x, val (T.P.i x) = 1

theorem character_exists (T : Twin G) : Nonempty T.Character := by
  obtain ⟨f,hf,hb⟩ := T.P.univ (ULift.{u} (Multiplicative ℤ)) 1
    (ULift.up (Multiplicative.ofAdd 1))
    (fun _ => by rw [MonoidHom.one_apply,MonoidHom.one_apply,mul_one,mul_inv_cancel])
  exact ⟨⟨(MulEquiv.ulift : ULift.{u} (Multiplicative ℤ) ≃* Multiplicative ℤ).toMonoidHom.comp f,congrArg (fun x => x.down.toAdd) hf,
    fun x => by change (f (T.P.i x)).down = 1;rw [hb];rfl⟩⟩

namespace Character

variable (χ : T.Character)

def degree (q : G ⧸ J) : ℤ := (χ.val (Quotient.out q)).toAdd

theorem degree_mk (hj : J ≤ χ.val.ker) (x : G) :
    χ.degree (QuotientGroup.mk x : G ⧸ J) = (χ.val x).toAdd := by
  have he := MonoidHom.mem_ker.mp (hj (QuotientGroup.eq.mp
    (Quotient.out_eq' (QuotientGroup.mk x : G ⧸ J))))
  rw [map_mul,map_inv,inv_mul_eq_one] at he
  exact congrArg Multiplicative.toAdd he

theorem degree_start (hj : J ≤ χ.val.ker) : χ.degree (start J) = 0 := by
  rw [start,χ.degree_mk hj,map_one,toAdd_one]

theorem degree_smul (hj : J ≤ χ.val.ker) (g : G) (q : G ⧸ J) :
    χ.degree (g • q) = (χ.val g).toAdd + χ.degree q := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  change χ.degree (QuotientGroup.mk (g*x) : G ⧸ J) = _
  rw [χ.degree_mk hj,χ.degree_mk hj,map_mul,toAdd_mul]

end Character

end Parafree.Coherence.Twin

end

/-!
## A cocycle on the whole HNN group, with trivial positive levels
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {T} {J : Subgroup G}

namespace Character

variable (χ : T.Character)

def assemble (hj : J ≤ χ.val.ker) (v : ℤ → T.Lift J) : T.P.B →* Bundle J where
  toFun b := ⟨fun q => ((v (-χ.degree q)).val b).left q,T.P.i b⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext q
      simp only [map_one]
    exact map_one _
  map_mul' := by
    intro x y
    apply SemidirectProduct.ext
    · funext q
      change ((v (-χ.degree q)).val (x*y)).left q =
        ((v (-χ.degree q)).val x).left q *
          ((v (-χ.degree ((T.P.i x)⁻¹ • q))).val y).left ((T.P.i x)⁻¹ • q)
      rw [Lift.product,χ.degree_smul hj,map_inv,χ.base,inv_one,toAdd_one,zero_add]
    exact map_mul _ _ _

theorem gluing (hj : J ≤ χ.val.ker) (v : ℤ → T.Lift J)
    (hv : ∀ n : ℤ, ∀ a : T.P.A, (v n).val (T.P.β a) * T.tip J =
      T.tip J * (v (n+1)).val a.val) (a : T.P.A) :
    χ.assemble hj v (T.P.β a) =
      T.tip J * χ.assemble hj v a.val * (T.tip J)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · funext q
    have hh := congrArg (fun x : Bundle J => x.left q) (hv (-χ.degree q) a)
    change ((v _).val (T.P.β a)).left q * 1 =
      1 * ((v (-χ.degree q+1)).val a.val).left (T.P.t⁻¹ • q) at hh
    change ((v (-χ.degree q)).val (T.P.β a)).left q * 1 =
      1 * ((v (-χ.degree (T.P.t⁻¹ • q))).val a.val).left (T.P.t⁻¹ • q)
    rw [χ.degree_smul hj,map_inv,toAdd_inv,χ.stable,
      show -(-1+χ.degree q) = -χ.degree q+1 by omega]
    exact hh
  exact eq_mul_inv_iff_mul_eq.mp (T.P.rel a).symm

theorem global (hj : J ≤ χ.val.ker) (f : T.Lift J)
    (hf : ∀ a : T.P.A, f.val a.val = flat (T.P.i a.val)) :
    ∃ k : G →* Bundle J, (∀ g, (k g).right = g) ∧ k T.P.t = T.tip J ∧
      (∀ b, (k (T.P.i b)).left (start J) = (f.val b).left (start J)) ∧
      ∀ b, ∀ q : G ⧸ J, 0 < χ.degree q → (k (T.P.i b)).left q = 1 := by
  obtain ⟨v,h0,hneg,hv⟩ := f.levels hf
  obtain ⟨k,ht,hb⟩ := T.P.univ (Bundle J) (χ.assemble hj v) (T.tip J) (χ.gluing hj v hv)
  let r := (rightProjection J).comp k
  have he : r.eqLocus (MonoidHom.id _) = ⊤ := by
    apply T.P.gen
    · change (k _).right = _
      rw [ht]
      rfl
    intro b
    change (k _).right = _
    rw [hb]
    rfl
  refine ⟨k,fun g => show g ∈ r.eqLocus (MonoidHom.id _) from
    he.symm ▸ Subgroup.mem_top g,ht,?_,?_⟩
  · intro b
    rw [hb]
    change ((v (-χ.degree (start J))).val b).left (start J) = _
    rw [χ.degree_start hj,neg_zero,h0]
  intro b q hq
  rw [hb]
  change ((v (-χ.degree q)).val b).left q = 1
  rw [hneg _ (by omega)]
  rfl

end Character

theorem tip_pow (T : Twin G) (J : Subgroup G) (n : ℕ) :
    T.tip J ^ n = flat (T.P.t^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih => rw [pow_succ,pow_succ,ih,flat_mul]

theorem lift_law {k : G →* Bundle J} (hr : ∀ g, (k g).right = g) :
    Law J (fun g => (k g).left (start J)) := by
  have h : Cocy (J := J) (⊤ : Subgroup G) (fun g => (k g).left) := by
    intro x _ y _ q
    dsimp only
    rw [map_mul,SemidirectProduct.mul_left,hr]
    rfl
  exact h.at_start le_top

end Parafree.Coherence.Twin

end
