module

public import Parafree.HmlGeometricZero
public import Parafree.HmlStallingsRelative
import Lean.Elab.Tactic.Omega

/-!
# Filling a simplicial exterior by products with a disk

Only a single edge of the sphere factor is needed. The filled space
is assumed to be simply connected with vanishing integral H₂.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.SphereFilling

open Kan Kan.Edge Kan.Cells

variable {X S : Shape} {G K A α : Type} [Group G] [Group K] [AddCommGroup A]

section Cochains

open FreeAbelianGroup

def Closed₂ (Y : Shape) (c : Y.obj 2 → A) : Prop :=
  ∀ z : Y.obj 3, c (Y.omitAt 0 z) - c (Y.omitAt 1 z) +
    c (Y.omitAt 2 z) - c (Y.omitAt 3 z) = 0

theorem primitive {Y : Shape} (hy : Y.Reduced) (hπ : Connected Y.Loops)
    (h₂ : Subsingleton (Y.ReducedH 2)) {c : Y.obj 2 → A} (hc : Closed₂ Y c) :
    ∃ b : Y.obj 1 → A, ∀ x : Y.obj 2,
      b (Y.omitAt 0 x) - b (Y.omitAt 1 x) + b (Y.omitAt 2 x) = c x := by
  have h₁ := Y.reduced_one hπ
  have h₀ : Y.D 0 = 0 := by
    apply lift_ext
    intro x
    have := hy.2
    change Y.D 0 (of x) = 0
    simp [Shape.D_apply,alt,Finset.sum_range_succ,
      Subsingleton.elim (Y.omitAt 0 x) (Y.omitAt 1 x)]
  have hs : Function.Surjective (Y.D 1) := by
    intro y
    let z : Y.Cy 1 := ⟨y,show Y.D 0 y = 0 by rw [h₀]; rfl⟩
    exact (Y.project_zero (x := z)).mp (Subsingleton.elim _ _)
  have he : (lift c).comp (Y.D 2) = 0 := by
    apply lift_ext
    intro z
    change lift c (Y.D 2 (of z)) = 0
    simpa [Shape.D_apply,alt,Finset.sum_range_succ,sub_eq_add_neg] using hc z
  have hk (x : Y.Chains 2) (hx : Y.D 1 x = 0) : lift c x = 0 := by
    let z : Y.Cy 2 := ⟨x,hx⟩
    obtain ⟨y,hy'⟩ := (Y.project_zero (x := z)).mp (Subsingleton.elim _ _)
    change Y.D 2 y = x at hy'
    rw [← hy']
    exact DFunLike.congr_fun he y
  let t := Coeff.descend (Y.D 1) hs (lift c) hk
  refine ⟨fun e => t (of e),fun x => ?_⟩
  have h : t (Y.D 1 (of x)) = lift c (of x) :=
    Coeff.descend_apply _ _ _ hk _
  simpa [Shape.D_apply,alt,Finset.sum_range_succ,sub_eq_add_neg] using h

end Cochains

variable (T : Attaching α S X) (v : S.obj 0) [Subsingleton (S.obj 1)]

def mer (i : α) := loop (T.boundary i (flag 1) (S.duplicate v))

theorem basepoint (i : α) (y : S.obj 1) : loop (T.boundary i (flag 0) y) = 1 := by
  let c : Circle 0 := arc (step_valid 0 0)
  have he : circle.pull (dup 0) (dup_valid (show 0 ≤ 0 by decide)) c = flag 0 := by
    rw [flag_eq (circle.pull _ (dup_valid (show 0 ≤ 0 by decide)) c : Circle 1),
      pull_circle _ _ le_rfl]
    rfl
  have hh := degenerate (T.boundary i c (S.omitAt 0 y))
  erw [Shape.duplicate,T.natural (dup_valid (show 0 ≤ 0 by decide)),he] at hh
  rwa [Subsingleton.elim (S.pull (dup 0) _ (S.omitAt 0 y)) y] at hh

theorem side_value {n j k : ℕ} (i : α) (c : Circle n) (y : S.obj n)
    (hj : j ≤ k) (hk : k ≤ n) :
    seg (T.boundary i c y) hj hk = mer T v i ^ (c.val k - c.val j) := by
  unfold Edge.seg
  erw [T.natural (side_valid hj hk),cut_side c hj hk]
  have hs := c.property.1.le hk
  rcases (show c.val k - c.val j = 0 ∨ c.val k - c.val j = 1 by omega) with hz|ho
  · rw [hz,pow_zero]
    exact basepoint _ _ _
  · rw [ho,pow_one,mer]
    rw [Subsingleton.elim (S.pull _ (side_valid hj hk) y) (S.duplicate v)]

theorem kills (hπ : Connected T.space.Loops) (t : Fundamental X →* G)
    (ht : ∀ i, t (mer T v i) = 1) : t = 1 := by
  let a : Attaching.Data T (nerve G) := {
    onBase := classify t
    onDisk := fun {_} _ {_} _ _ => bar _ (fun _ => 1)
    natural := by
      intro m n f g i hf hg y
      rw [pull_bar]
      rfl
    boundary := by
      intro n i f hf hn y
      apply tuple_eq
      intro j hj
      rw [bar_at _ hj,classify_position _ _ hj,side_value T v,map_pow,ht,one_pow,inv_one,one_mul] }
  have : Subsingleton (T.space.Homotopy 0) := simply_connected hπ
  have : Subsingleton (Fundamental T.space) := (fundamentalIso T.space).surjective.subsingleton
  apply Edge.hom_ext
  intro x
  change t (loop x) = 1
  have he := read_edge a.glue (T.base.atLevel 1 x)
  rw [Subsingleton.elim (loop _) 1,map_one] at he
  change 1 = ((classify t).atLevel 1 x : Tuple G 1).val 1 at he
  rw [classify_position _ _ le_rfl,seg_self] at he
  exact he.symm

theorem normal (hπ : Connected T.space.Loops) :
    Subgroup.normalClosure (Set.range (mer T v)) = ⊤ := by
  let N := Subgroup.normalClosure (Set.range (mer T v))
  have h : QuotientGroup.mk' N = 1 := kills T v hπ _ fun i =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)
  apply top_unique
  intro x _
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h x)


theorem fullTwo (f : ℕ → ℕ) : Full 2 f ↔ f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 := by
  refine ⟨?_,fun h => ⟨h.1,h.2.2,1,by decide,h.2.1⟩⟩
  rintro ⟨h,g,i,hi,u⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega

def extend (c : X.obj 2 → A) (w : α → A) : T.space.obj 2 → A :=
  Sum.elim c fun z => w z.1

omit [Subsingleton (S.obj 1)] in
theorem closed_extend {c : X.obj 2 → A} (hc : Closed₂ X c)
    (hb : ∀ i (u : Circle 2) y, c (T.boundary i u y) = 0) (w : α → A) :
    Closed₂ T.space (extend T c w) := by
  classical
  rintro (z|⟨i,t,y⟩)
  · exact hc z
  let f := t.val
  have he (j : ℕ) : extend T c w (T.space.omitAt j (Sum.inr (i,t,y))) =
      if Full 2 (f ∘ skip j) then w i else 0 := by
    change extend T c w (T.disk i (t.property.1.comp (skip_valid 2 j)) (S.omitAt j y)) = _
    by_cases h : Full 2 (f ∘ skip j)
    · rw [if_pos h,Attaching.disk,dif_pos h]
      rfl
    rw [if_neg h,T.disk_boundary _ _ _ h]
    exact hb _ _ _
  rw [he,he,he,he,fullTwo,fullTwo,fullTwo,fullTwo]
  obtain ⟨h₀,h₃,j,hj,h₁⟩ := t.property.2.1
  have h := t.property.1.1 (show 1 ≤ 2 by decide)
  have h₂ := t.property.1.le (show 2 ≤ 3 by decide)
  have a : (f 1 = 0 ∧ f 2 = 1) ∨ (f 1 = 1 ∧ f 2 = 1) ∨ (f 1 = 1 ∧ f 2 = 2) := by
    unfold f
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> omega
  rcases a with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;>
    simp [skip,f] at l r ⊢ <;> simp [l,r,h₀,h₃]


/-- The value on each meridian can be chosen independently. -/
theorem solve (hx : X.Reduced) (hπ : Connected T.space.Loops)
    (h₂ : Subsingleton (T.space.ReducedH 2)) {c : X.obj 2 → A} (hc : Closed₂ X c)
    (hb : ∀ i (u : Circle 2) y, c (T.boundary i u y) = 0) (w : α → A) :
    ∃ a : X.obj 1 → A, (∀ x : X.obj 2,
      a (X.omitAt 0 x) - a (X.omitAt 1 x) + a (X.omitAt 2 x) = c x) ∧
      ∀ i, a (T.boundary i (flag 1) (S.duplicate v)) = w i := by
  obtain ⟨b,hb'⟩ := primitive (T.reduced hx) hπ h₂ (closed_extend T hc hb (-w))
  let a : X.obj 1 → A := fun e => b (Sum.inl e)
  have ha (x : X.obj 2) :
      a (X.omitAt 0 x) - a (X.omitAt 1 x) + a (X.omitAt 2 x) = c x :=
    hb' (Sum.inl x)
  refine ⟨a,ha,fun i => ?_⟩
  let y := S.duplicate (S.duplicate v)
  let u : Circle 2 := arc (step_valid 2 0)
  have h0 (j : ℕ) : X.omitAt j (T.boundary i u y) =
      T.boundary i (flag 0) (S.duplicate v) := by
    rw [Shape.omitAt,T.natural,Subsingleton.elim (S.pull _ _ y) (S.duplicate v)]
    congr 1
    rw [flag_eq (circle.pull _ (skip_valid 1 j) u : Circle 1),pull_circle _ _ le_rfl]
    rfl
  have hz := ha (T.boundary i u y)
  rw [hb,h0,h0,h0,sub_self,zero_add] at hz
  have hi : Valid 2 2 id := ⟨monotone_id,le_rfl⟩
  have hd (j : ℕ) : T.space.omitAt j (T.disk i hi y) =
      Sum.inl (T.boundary i
        (flag (if skip j 0 = 0 ∧ skip j 1 = 2 then 1 else 0)) (S.duplicate v)) := by
    have hn : ¬Full 1 (id ∘ skip j) := by
      rintro ⟨h,g,k,hk,e⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> omega
    change T.pull (skip_valid 1 j) _ = _
    rw [T.pull_disk,T.disk_boundary _ _ _ hn,Subsingleton.elim (S.pull _ _ y) (S.duplicate v),
      flag_eq (rim _ : Circle 1),rim_at _ le_rfl]
    rfl
  have hh := hb' (T.disk i hi y)
  rw [hd,hd,hd,Attaching.disk,dif_pos (show Full 2 id from ⟨rfl,rfl,1,by decide,rfl⟩)] at hh
  change a (T.boundary i (flag 0) (S.duplicate v)) -
    a (T.boundary i (flag 1) (S.duplicate v)) +
    a (T.boundary i (flag 0) (S.duplicate v)) = -(w i) at hh
  rwa [hz,zero_sub,add_zero,neg_inj] at hh

end Parafree.Pro.Homology.Revised.SphereFilling

end
