module

public import Parafree.HmlVogelLocal
public import Parafree.HmlGeometricZero
public import Parafree.HmlActualCone
public import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Fundamental groups and integral chains in the Kan loop convention
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

abbrev π (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] := ModB X 0

def πmap (u : Morph X Y) : π X →* π Y := u.push 0

theorem πmap_apply (u : Morph X Y) (x : X 0) : πmap u (q x) = q (u.map 0 x) := rfl

theorem πmap_comp (u : Morph X Y) (v : Morph Y W) :
    πmap (v.comp u) = (πmap v).comp (πmap u) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (B X 0) x
  rfl

theorem coequal (x : X 1) : q (d 0 x) = q (d 1 x) :=
  q_eq x rfl rfl (by intros;omega) (Subgroup.mem_top _)

theorem descends (p : X 0 →* G) (hp : ∀ x : X 1, p (d 0 x) = p (d 1 x)) :
    ∃ r : π X →* G, ∀ x, r (q x) = p x := by
  have he : B X 0 ≤ p.ker := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_B.mp hx
    rw [MonoidHom.mem_ker,hp,hy 0 le_rfl,map_one]
  exact ⟨QuotientGroup.lift _ p he,fun _ => rfl⟩

theorem induced_ab (f : F →* G) (x : F) : abMap f (ab x) = ab (f x) := rfl

theorem ab_zero (x : X 1) : bd X 0 (ab x) = ab (d 0 x) - ab (d 1 x) := by
  simp [bd_ab,alt,Finset.sum_range_succ,sub_eq_add_neg]

theorem ab_one' (x : X 2) :
    bd X 1 (ab x) = ab (d 0 x) - ab (d 1 x) + ab (d 2 x) := by
  simp [bd_ab,alt,Finset.sum_range_succ,sub_eq_add_neg]

theorem bd_natural (u : Morph X Y) (x : Ab (X (n+1))) :
    abMap (u.map n) (bd X n x) = bd Y n (abMap (u.map (n+1)) x) := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  rw [bd_ab,map_alt,induced_ab,bd_ab]
  simp only [induced_ab,u.face]

theorem π_natural (u : Morph X Y) (x : Ab (X 0)) :
    abMap q (abMap (u.map 0) x) = abMap (πmap u) (abMap q x) := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  rfl

theorem π_boundary (y : Ab (X 1)) : abMap q (bd X 0 y) = 0 := by
  obtain ⟨a,rfl⟩ := ab_surjective y
  rw [ab_zero,map_sub,induced_ab,induced_ab,coequal,sub_self]

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## The first two relative chain groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

theorem π_onto (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] :
    Function.Surjective (abMap (q : X 0 →* π X)) := by
  intro z
  obtain ⟨x,rfl⟩ := ab_surjective z
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (B X 0) x
  exact ⟨ab y,rfl⟩

theorem π_exact (x : Ab (X 0)) (hx : abMap q x = 0) : ∃ y, bd X 0 y = x := by
  let L := (bd X 0).range
  let p := QuotientAddGroup.mk' L
  let f : X 0 →* Multiplicative (Ab (X 0) ⧸ L) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (p (ab g))) (by
      intro a b
      rw [ab_mul,map_add]
      rfl)
  have he (y : X 1) : f (d 0 y) = f (d 1 y) := by
    apply Multiplicative.toAdd.injective
    change p (ab (d 0 y)) = p (ab (d 1 y))
    rw [← sub_eq_zero,← map_sub,← ab_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨ab y,rfl⟩
  obtain ⟨r,hr⟩ := descends f he
  obtain ⟨a,rfl⟩ := ab_surjective x
  have ha : Abelianization.of (q a) = 1 := congrArg Additive.toMul hx
  have hb : f a = 1 := by rw [← hr,← Abelianization.lift_apply_of r,ha,map_one]
  exact (QuotientAddGroup.eq_zero_iff _).mp (congrArg Multiplicative.toAdd hb)

def boundary (u : Morph X Y) : Ab (Y 1) × Ab (X 0) →+ Ab (Y 0) :=
  ((bd Y 0).comp (AddMonoidHom.fst _ _)) -
    ((abMap (u.map 0)).comp (AddMonoidHom.snd _ _))

theorem boundary_pair (u : Morph X Y) (a : Ab (Y 1)) (b : Ab (X 0)) :
    boundary u (a,b) = bd Y 0 a - abMap (u.map 0) b := rfl

/-- Relative acyclicity in degrees one and two. The loop groups shift
the indices of the reduced chains by one. -/
structure Low (u : Morph X Y) : Prop where
  onto : Function.Surjective (boundary u)
  exact₂ : ∀ (a : Ab (Y 1)) (b : Ab (X 0)), bd Y 0 a = abMap (u.map 0) b →
    ∃ (z : Ab (Y 2)) (t : Ab (X 1)), a = bd Y 1 z + abMap (u.map 1) t ∧ b = bd X 0 t

/-- The higher relative degree k+3. -/
def High (u : Morph X Y) (k : ℕ) : Prop :=
  ∀ (a : Ab (Y (k+2))) (b : Ab (X (k+1))), bd Y (k+1) a = abMap (u.map (k+1)) b →
    bd X k b = 0 →
    ∃ (z : Ab (Y (k+3))) (t : Ab (X (k+2))),
      a = bd Y (k+2) z + abMap (u.map (k+2)) t ∧ b = bd X (k+1) t

def AcyclicMap (u : Morph X Y) := Low u ∧ ∀ k, High u k

theorem Low.first (h : Low u) : Function.Bijective (abMap (πmap u)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := π_onto X x
    rw [← π_natural] at hx
    obtain ⟨a,ha⟩ := π_exact _ hx
    obtain ⟨_,t,_,rfl⟩ := h.exact₂ a b ha
    exact π_boundary t
  intro y
  obtain ⟨z,rfl⟩ := π_onto Y y
  obtain ⟨⟨a,b⟩,rfl⟩ := h.onto z
  exact ⟨-abMap q b,by rw [boundary_pair,map_sub,π_boundary,map_neg,π_natural,zero_sub]⟩

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Relative acyclicity when both spaces have graph homology
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

def GraphHomology (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] : Prop :=
  ∀ n : ℕ, ExactAt X n

theorem AcyclicMap.of_graph (hx : GraphHomology X) (hy : GraphHomology Y)
    (hi : Function.Bijective (abMap (πmap u))) : AcyclicMap u := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro y
    obtain ⟨x,hx'⟩ := hi.2 (abMap q y)
    obtain ⟨b,rfl⟩ := π_onto X x
    have he : abMap q (y - abMap (u.map 0) b) = 0 := by
      rw [map_sub,π_natural,hx',sub_self]
    obtain ⟨a,ha⟩ := π_exact _ he
    exact ⟨(a,-b),by rw [boundary_pair,ha,map_neg,sub_neg_eq_add,sub_add_cancel]⟩
  · intro a b he
    have hb : abMap q b = 0 := by
      apply hi.1
      rw [← π_natural,← he,π_boundary,map_zero]
    obtain ⟨t,rfl⟩ := π_exact _ hb
    have ha : bd Y 0 (a - abMap (u.map 1) t) = 0 := by rw [map_sub,he,bd_natural,sub_self]
    obtain ⟨z,hz⟩ := hy 0 _ ha
    exact ⟨z,t,by rw [hz,sub_add_cancel],rfl⟩
  intro k a b he hb
  obtain ⟨t,rfl⟩ := hx k _ hb
  have ha : bd Y (k+1) (a - abMap (u.map (k+2)) t) = 0 := by
    rw [map_sub,he,bd_natural,sub_self]
  obtain ⟨z,hz⟩ := hy (k+1) _ ha
  exact ⟨z,t,by rw [hz,sub_add_cancel],rfl⟩

theorem AcyclicMap.graph (h : AcyclicMap u) (hx : GraphHomology X) : GraphHomology Y := by
  intro k a ha
  cases k with
  | zero =>
    obtain ⟨z,t,he,ht⟩ := h.1.exact₂ a 0 (by rw [ha,map_zero])
    obtain ⟨v,rfl⟩ := hx 0 _ ht.symm
    exact ⟨z + abMap (u.map 2) v,by rw [map_add,← bd_natural,← he]⟩
  | succ k =>
    obtain ⟨z,t,he,ht⟩ := h.2 k a 0 (by rw [ha,map_zero]) (map_zero _)
    obtain ⟨v,rfl⟩ := hx (k+1) _ ht.symm
    exact ⟨z + abMap (u.map (k+3)) v,by rw [map_add,← bd_natural,← he]⟩

theorem Low.integrate (h : Low u) {D : Type} [AddCommGroup D]
    (a : Ab (Y 1) →+ D) (b : Ab (X 0) →+ D)
    (hz : ∀ z, a (bd Y 1 z) = 0)
    (ht : ∀ t, a (abMap (u.map 1) t) = b (bd X 0 t)) :
    ∃ c : Ab (Y 0) →+ D, (∀ y, c (bd Y 0 y) = a y) ∧ (∀ x, c (abMap (u.map 0) x) = b x) := by
  let v : Ab (Y 1) × Ab (X 0) →+ D :=
    a.comp (AddMonoidHom.fst _ _) - b.comp (AddMonoidHom.snd _ _)
  have he : (boundary u).ker ≤ v.ker := by
    rintro ⟨y,x⟩ h'
    change bd Y 0 y - abMap (u.map 0) x = 0 at h'
    obtain ⟨z,t,rfl,rfl⟩ := h.exact₂ y x (sub_eq_zero.mp h')
    change a (bd Y 1 z + abMap (u.map 1) t) - b (bd X 0 t) = 0
    rw [map_add,hz,zero_add,ht,sub_self]
  let c := (boundary u).liftOfSurjective h.onto ⟨v,he⟩
  have hc (y x) : c (bd Y 0 y - abMap (u.map 0) x) = a y - b x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (y,x)
  exact ⟨c,fun y => by simpa using hc y 0,fun x => by simpa using hc 0 x⟩

end Parafree.Pro.Homology.Revised.Vogel

end
