module

public import Parafree.HmlSphereFilling
import Lean.Elab.Tactic.Omega

/-!
# Central lifts with prescribed meridians

Edge labels satisfying the triangle relation give a map to the nerve.
A normalized central extension cocycle can thus be corrected on edges
using the relative cochain calculation on the filled space.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.SphereFilling

open Kan Kan.Edge Kan.Cells

variable {X S : Shape} {Q V G A α : Type} [Group Q] [Group V] [Group G] [AddCommGroup A]

section Labels

variable {n m i j k : ℕ} {f : ℕ → ℕ}

def label (L : X.obj 1 → G) (x : X.obj n) (hi : i ≤ j) (hj : j ≤ n) : G :=
  L (X.pull (side i j) (side_valid hi hj) x)

omit [Group G] in
theorem label_pull (L : X.obj 1 → G) (x : X.obj n) (hf : Valid m n f)
    (hi : i ≤ j) (hj : j ≤ m) :
    label L (X.pull _ hf x) hi hj = label L x (hf.1 hi) (hf.le hj) := by
  rw [label,X.trans,label]
  apply congrArg L
  apply X.congr
  intro u _
  simp only [Function.comp_apply,Edge.side]
  split <;> rfl

def Triangle (L : X.obj 1 → G) : Prop :=
  ∀ z : X.obj 2, L (X.omitAt 2 z) * L (X.omitAt 0 z) = L (X.omitAt 1 z)

theorem label_along {L : X.obj 1 → G} (h : Triangle (X := X) L)
    (x : X.obj n) (hi : k ≤ i) (hj : i ≤ j) (hn : j ≤ n) :
    label L x hi (hj.trans hn) * label L x hj hn = label L x (hi.trans hj) hn := by
  let v : ℕ → ℕ := fun r => if r = 0 then k else if r = 1 then i else j
  have hv : Valid 2 n v := by
    constructor
    · intro a b hab
      unfold v
      split_ifs <;> omega
    · exact hn
  have he := h (X.pull v hv x)
  unfold Shape.omitAt at he
  rw [X.trans,X.trans,X.trans] at he
  refine Eq.trans ?_ (he.trans ?_)
  · congr 1 <;> unfold label <;> apply congrArg L <;> apply X.congr <;>
      intro r hr <;> rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> rfl
  · unfold label
    apply congrArg L
    apply X.congr
    intro r hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> rfl

def pos (L : X.obj 1 → G) (x : X.obj n) (i : ℕ) :=
  label L x (Nat.zero_le (min i n)) (min_le_right i n)

omit [Group G] in
theorem pos_at (L : X.obj 1 → G) (x : X.obj n) (hi : i ≤ n) :
    pos L x i = label L x (Nat.zero_le i) hi := by
  unfold pos
  simp only [min_eq_left hi]

theorem pos_pull {L : X.obj 1 → G} (h : Triangle (X := X) L)
    (x : X.obj n) (hf : Valid m n f) (hi : i ≤ m) :
    pos L (X.pull f hf x) i = (pos L x (f 0))⁻¹ * pos L x (f i) := by
  rw [pos_at _ _ hi,label_pull,pos_at _ _ (hf.le (Nat.zero_le _)),
    pos_at _ _ (hf.le hi),eq_inv_mul_iff_mul_eq]
  exact label_along h _ _ _ _

theorem edge_hom {L : X.obj 1 → G} (h : Triangle (X := X) L) :
    ∃ t : Fundamental X →* G, ∀ x, t (loop x) = L x := by
  let u : Shape.Map X (nerve G) := {
    atLevel := fun n x => bar n (pos L x)
    natural := by
      intro m n f hf x
      rw [pull_bar hf]
      apply tuple_eq
      intro i hi
      rw [bar_at _ hi,bar_at _ hi]
      simp only [Function.comp_apply,pos_pull h x hf (Nat.zero_le m),pos_pull h x hf hi,
        inv_mul_cancel,inv_one,one_mul] }
  refine ⟨classifyBack u,fun x => ?_⟩
  have hz : label L x (Nat.zero_le 0) (Nat.zero_le 1) = 1 := by
    apply mul_right_cancel (b := label L x (Nat.zero_le 1) le_rfl)
    rw [one_mul]
    exact label_along h _ _ _ _
  rw [read_edge]
  change (bar 1 (pos L x)).val 1 = _
  rw [bar_at _ le_rfl,pos_at _ _ (Nat.zero_le 1),hz,inv_one,one_mul,pos_at _ _ le_rfl]
  apply congrArg L
  exact (X.congr (g := id) (fun j hj => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl) x).trans (X.ident _)

end Labels


def onFaces (c : Fundamental X → Fundamental X → A) (x : X.obj 2) :=
  c (Edge.seg x (show 0 ≤ 1 by decide) (by decide))
    (Edge.seg x (show 1 ≤ 2 by decide) le_rfl)

theorem closed_faces {c : Fundamental X → Fundamental X → A} (hc : Surface.Closed c) :
    Closed₂ X (onFaces c) := by
  intro z
  have h := hc (Edge.seg z (show 0 ≤ 1 by decide) (by decide))
    (Edge.seg z (show 1 ≤ 2 by decide) (by decide)) (Edge.seg z (show 2 ≤ 3 by decide) le_rfl)
  have h₁ := Edge.along z (show 0 ≤ 1 by decide) (show 1 ≤ 2 by decide) (by decide)
  have h₂ := Edge.along z (show 1 ≤ 2 by decide) (show 2 ≤ 3 by decide) le_rfl
  rw [h₁,h₂] at h
  simp only [onFaces,Shape.omitAt,seg_pull]
  exact h

theorem loop_face (x : X.obj 2) (j : ℕ) :
    loop (X.omitAt j x) = Edge.seg x ((skip_valid 1 j).1 (Nat.zero_le 1)) (skip_valid 1 j).2 := by
  rw [← seg_self,Shape.omitAt,seg_pull]

omit [AddCommGroup A] in
theorem face_eq (c : Fundamental X → Fundamental X → A) (x : X.obj 2) :
    onFaces c x = c (loop (X.omitAt 2 x)) (loop (X.omitAt 0 x)) := by
  rw [loop_face,loop_face]
  rfl

theorem loop_triangle (x : X.obj 2) :
    loop (X.omitAt 2 x) * loop (X.omitAt 0 x) = loop (X.omitAt 1 x) := by
  rw [loop_face,loop_face,loop_face]
  exact Edge.triangle x

variable (T : Attaching α S X) (v : S.obj 0) [Subsingleton (S.obj 1)]

include v in
theorem rim_zero {c : Fundamental X → Fundamental X → A}
    (hl : ∀ x, c 1 x = 0) (hr : ∀ x, c x 1 = 0) (i : α) (u : Circle 2) (y : S.obj 2) :
    onFaces c (T.boundary i u y) = 0 := by
  rw [onFaces,side_value T v,side_value T v]
  have hu := u.property.1.2
  rcases (show u.val 1 - u.val 0 = 0 ∨ u.val 2 - u.val 1 = 0 by omega) with h|h
  · rw [h,pow_zero,hl]
  · rw [h,pow_zero,hr]


/-- Lift through any central epimorphism, with fixed values on the meridians. -/
theorem lift_meridians (hx : X.Reduced) (hπ : Connected T.space.Loops)
    (h₂ : Subsingleton (T.space.ReducedH 2)) (q : Q →* V)
    (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center Q)
    (f : Fundamental X →* V) (u : α → Q) (hu : ∀ i, q (u i) = f (mer T v i)) :
    ∃ t : Fundamental X →* Q, q.comp t = f ∧ ∀ i, t (mer T v i) = u i := by
  let Z := q.ker
  let _ : CommGroup Z :=
    { __ := Z.toGroup
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val) }
  choose s₀ hs₀ using fun x => hq (f x)
  let s (x : Fundamental X) := (s₀ 1)⁻¹ * s₀ x
  have hs (x : Fundamental X) : q (s x) = f x := by
    unfold s
    rw [map_mul,map_inv,hs₀,hs₀,map_one,inv_one,one_mul]
  have hone : s 1 = 1 := inv_mul_cancel _
  have hm (x y : Fundamental X) : s x * s y * (s (x*y))⁻¹ ∈ Z := by
    change q _ = 1
    rw [map_mul,map_inv,map_mul,hs,hs,hs,map_mul,mul_inv_cancel]
  let d (x y : Fundamental X) : Z := ⟨_,hm x y⟩
  have hd (x y : Fundamental X) : (d x y).val * s (x*y) = s x * s y := inv_mul_cancel_right _ _
  let c (x y : Fundamental X) := Additive.ofMul (d x y)
  have he (x y z : Fundamental X) : d x y * d (x*y) z = d y z * d x (y*z) := by
    apply Subtype.ext
    apply mul_right_cancel (b := s (x*y*z))
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc (d x y).val,hd,
      ← mul_assoc,hd,mul_assoc (d y z).val,mul_assoc x y z,hd,← mul_assoc (d y z).val,
      ← Subgroup.mem_center_iff.mp (hc (d y z).property) (s x),mul_assoc (s x) (d y z).val,hd,mul_assoc]
  have hc' : Surface.Closed c := by
    intro x y z
    have hh : c x y + c (x*y) z = c y z + c x (y*z) := by
      exact congrArg Additive.ofMul (he x y z)
    calc
      _ = (c y z + c x (y*z)) - (c x y + c (x*y) z) := by abel
      _ = 0 := by rw [hh,sub_self]
  have hl (x) : c 1 x = 0 := by
    apply Additive.ofMul.injective
    apply Subtype.ext
    change s 1 * s x * (s (1*x))⁻¹ = 1
    rw [hone,one_mul,one_mul,mul_inv_cancel]
  have hr (x) : c x 1 = 0 := by
    apply Additive.ofMul.injective
    apply Subtype.ext
    change s x * s 1 * (s (x*1))⁻¹ = 1
    rw [hone,mul_one,mul_one,mul_inv_cancel]
  let w (i : α) : Z := ⟨s (mer T v i) * (u i)⁻¹,by
    change q _ = 1
    rw [map_mul,map_inv,hs,hu,mul_inv_cancel]⟩
  obtain ⟨b,hb,hfix⟩ := solve T v hx hπ h₂ (closed_faces hc') (rim_zero T v hl hr)
    (fun i => Additive.ofMul (w i))
  let a (e : X.obj 1) := (b e).toMul
  let L (e : X.obj 1) := (a e).val⁻¹ * s (loop e)
  have ht : Triangle (X := X) L := by
    intro z
    let x := X.omitAt 2 z
    let y := X.omitAt 0 z
    let r := X.omitAt 1 z
    have heq : loop x * loop y = loop r := loop_triangle z
    have ha : a x * a y = d (loop x) (loop y) * a r := by
      apply Additive.ofMul.injective
      change b x + b y = c (loop x) (loop y) + b r
      have he' := hb z
      rw [face_eq] at he'
      change b y - b r + b x = c (loop x) (loop y) at he'
      rw [← he']
      abel
    change (a x).val⁻¹ * s (loop x) * ((a y).val⁻¹ * s (loop y)) = (a r).val⁻¹ * s (loop r)
    have hcent (g : Q) : g * (a y).val⁻¹ = (a y).val⁻¹ * g :=
      Subgroup.mem_center_iff.mp ((Subgroup.center Q).inv_mem (hc (a y).property)) g
    rw [mul_assoc (a x).val⁻¹ (s (loop x)),← mul_assoc (s (loop x)),hcent,
      mul_assoc (a y).val⁻¹,← mul_assoc,← hd]
    have hm' : (a x).val⁻¹ * (a y).val⁻¹ * (d (loop x) (loop y)).val = (a r).val⁻¹ := by
      rw [← mul_inv_rev,Subgroup.mem_center_iff.mp (hc (a x).property) (a y).val,
        ← Subgroup.coe_mul,ha,Subgroup.coe_mul,mul_inv_rev,inv_mul_cancel_right]
    rw [← mul_assoc,hm',heq]
  obtain ⟨t,ht'⟩ := edge_hom ht
  refine ⟨t,?_,fun i => ?_⟩
  · apply Edge.hom_ext
    intro e
    rw [MonoidHom.comp_apply,ht']
    unfold L
    rw [map_mul,map_inv,
      show q (a e).val = 1 from (a e).property,inv_one,one_mul,hs]
  · have hw : a (T.boundary i (flag 1) (S.duplicate v)) = w i :=
      congrArg Additive.toMul (hfix i)
    rw [mer,ht']
    unfold L
    rw [hw,inv_mul_eq_iff_eq_mul]
    exact (inv_mul_cancel_right _ _).symm


theorem lifts (hx : X.Reduced) (hπ : Connected T.space.Loops)
    (h₂ : Subsingleton (T.space.ReducedH 2)) (v₀ : S.obj 0) :
    Stallings.Lifts (Fundamental X) := by
  intro B C _ _ q hq hc f
  choose u hu using fun i => hq (f (mer T v₀ i))
  obtain ⟨t,ht,_⟩ := lift_meridians T v₀ hx hπ h₂ q hq hc f u hu
  exact ⟨t,ht⟩

abbrev μ := FreeGroup.lift (mer T v)

omit [Subsingleton (S.obj 1)] in
theorem mu_of (i : α) : μ T v (FreeGroup.of i) = mer T v i := FreeGroup.lift_apply_of

theorem full (hπ : Connected T.space.Loops) : Acyclic.Full (μ T v) := by
  let a := (Abelianization.of (G := Fundamental X)).comp (μ T v)
  let k := (QuotientGroup.mk' a.range).comp Abelianization.of
  have h : k = 1 := by
    apply kills T v hπ
    intro i
    exact (QuotientGroup.eq_one_iff _).mpr ⟨FreeGroup.of i,congrArg Abelianization.of (mu_of T v i)⟩
  intro x
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h x)

theorem stages (hx : X.Reduced) (hπ : Connected T.space.Loops)
    (h₂ : Subsingleton (T.space.ReducedH 2)) : Orr.Stages (μ T v) := by
  apply Stallings.Lifts.stages (lifts T hx hπ h₂ v)
  let q : Abelianization (FreeGroup α) →* Unit := 1
  have hq : Function.Surjective q := fun y => ⟨1,Subsingleton.elim _ _⟩
  have hc : q.ker ≤ Subgroup.center _ := fun _ _ => Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _
  obtain ⟨t,_,ht⟩ := lift_meridians T v hx hπ h₂ q hq hc 1
    (fun i => Abelianization.of (FreeGroup.of i)) (fun _ => Subsingleton.elim _ _)
  have he : t.comp (μ T v) = Abelianization.of := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,mu_of,ht]
  constructor
  · have hl : Function.LeftInverse (Abelianization.lift t) (Abelianization.map (μ T v)) := by
      intro x
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup α)) x
      change Abelianization.lift t (Abelianization.of (μ T v a)) = Abelianization.of a
      rw [Abelianization.lift_apply_of]
      exact DFunLike.congr_fun he a
    exact hl.injective
  · intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (Fundamental X)) x
    obtain ⟨b,hb⟩ := full T v hπ a
    exact ⟨Abelianization.of b,hb⟩

end Parafree.Pro.Homology.Revised.SphereFilling

end
