module

public import Parafree.HmlLocalExcision
public import Parafree.HmlStallingsRelative

/-!
# Extending local transports through central quotients

The defect lives in the kernel on sufficiently small triples. Its values
on other triples are irrelevant and are set to the identity.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology

variable {X G Q K : Type} [TopologicalSpace X] [Group G] [Group Q] [Group K]
  {U V B : Set X}

def Law (f : X → X → G) (O : Set X) : Prop :=
  ∀ x ∈ O, ∀ y ∈ O, ∀ z ∈ O, f x y * f y z = f x z

structure Flat (S : Set X) (f : X → X → G) : Prop where
  diag (x : X) : f x x = 1
  local_law : Near S (Law f)

def Agree (S : Set X) (f g : X → X → G) : Prop :=
  Near S (fun O => ∀ x ∈ O, ∀ y ∈ O, f x y = g x y)

theorem Flat.map {f : X → X → G} (h : Flat U f) (p : G →* K) :
    Flat U (fun x y => p (f x y)) := by
  refine ⟨fun x => by rw [h.diag,map_one],fun x hx => ?_⟩
  obtain ⟨O,hO,he⟩ := h.local_law _ hx
  exact ⟨O,hO,fun _ ha _ hb _ hc => (map_mul _ _ _).symm.trans (congrArg p (he _ ha _ hb _ hc))⟩

def Primitives (U B : Set X) : Prop :=
  ∀ {A : Type} [AddCommGroup A] {c : X → X → X → A}, Normalized c →
    Near U (ClosedOn c) → Near (B ∩ U) (ZeroOn c) →
    ∃ b : X → X → A, (∀ x, b x x = 0) ∧
      (∀ x ∈ B, ∀ y ∈ B, b x y = 0) ∧ Near U (PrimitiveOn c b)

theorem lift_general (h : Primitives U B) (p : Q →* K) (hp : Function.Surjective p)
    (hcen : p.ker ≤ Subgroup.center Q) {v : X → X → K} (hv : Flat U v)
    {u : X → X → Q} (hu : Flat (B ∩ U) u)
    (hr : Agree (B ∩ U) v (fun x y => p (u x y))) :
    ∃ t : X → X → Q, Flat U t ∧ (∀ x y, p (t x y) = v x y) ∧ Agree (B ∩ U) t u := by
  classical
  let Z := p.ker
  let _ : CommGroup Z :=
    { __ := Z.toGroup
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hcen y.property) x.val) }
  choose l hl using hp
  let s (x y : X) := if v x y = p (u x y) then u x y else l (v x y)
  have hs (x y) : p (s x y) = v x y := by
    unfold s
    split
    · exact Eq.symm (by assumption)
    exact hl _
  have hd (x) : s x x = 1 := by simp [s,hv.diag,hu.diag]
  let r (x y z : X) := s x y * s y z * (s x z)⁻¹
  let k (x y z : X) : Z := if h : r x y z ∈ Z then ⟨_,h⟩ else 1
  let c (x y z : X) := Additive.ofMul (k x y z)
  have hz (x y z) (hr : r x y z = 1) : c x y z = 0 := by
    have hk : k x y z = 1 := by
      unfold k
      rw [dif_pos (show r x y z ∈ Z from hr.symm ▸ Z.one_mem)]
      exact Subtype.ext hr
    unfold c
    rw [hk]
    rfl
  have hn : Normalized c := fun x y =>
    ⟨hz _ _ _ (by simp [r,hd]),hz _ _ _ (by simp [r,hd])⟩
  have he {O} (hf : Law v O) {x y z} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) :
      (k x y z).val * s x z = s x y * s y z := by
    have hm : r x y z ∈ Z := by
      change p (s x y * s y z * (s x z)⁻¹) = 1
      rw [map_mul,map_mul,map_inv,hs,hs,hs,hf _ hx _ hy _ hz,mul_inv_cancel]
    unfold k
    rw [dif_pos hm]
    exact inv_mul_cancel_right _ _
  have hc : Near U (ClosedOn c) := by
    intro a ha
    obtain ⟨O,hO,hf⟩ := hv.local_law _ ha
    refine ⟨O,hO,?_⟩
    intro x hx y hy z hz w hw
    have hm : k x y z * k x z w = k y z w * k x y w := by
      apply Subtype.ext
      apply mul_right_cancel (b := s x w)
      rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc (k x y z).val,he hf hx hz hw,
        ← mul_assoc,he hf hx hy hz,mul_assoc (k y z w).val,he hf hx hy hw,
        ← mul_assoc (k y z w).val,← Subgroup.mem_center_iff.mp (hcen (k y z w).property),
        mul_assoc (s x y) (k y z w).val,he hf hy hz hw,mul_assoc]
    have hh : c x y z + c x z w = c y z w + c x y w := congrArg Additive.ofMul hm
    calc
      _ = (c y z w + c x y w) - (c x y z + c x z w) := by abel
      _ = 0 := by rw [hh,sub_self]
  have hb : Near (B ∩ U) (ZeroOn c) := by
    intro a ha
    obtain ⟨O,hO,hf⟩ := hr _ ha
    obtain ⟨P,hP,hg⟩ := hu.local_law _ ha
    refine ⟨O ∩ P,inter_mem hO hP,?_⟩
    intro x hx y hy z hz'
    apply hz
    unfold r s
    rw [if_pos (hf _ hx.1 _ hy.1),if_pos (hf _ hy.1 _ hz'.1),
      if_pos (hf _ hx.1 _ hz'.1),hg _ hx.2 _ hy.2 _ hz'.2,mul_inv_cancel]
  obtain ⟨b,hdiag,hfix,hb'⟩ := h hn hc hb
  let a (x y : X) := (b x y).toMul
  let t (x y : X) := (a x y).val⁻¹ * s x y
  refine ⟨t,⟨?_,?_⟩,?_,?_⟩
  · intro x
    have ha : a x x = 1 := congrArg Additive.toMul (hdiag x)
    unfold t
    rw [ha,Subgroup.coe_one,inv_one,one_mul,hd]
  · intro l hl
    obtain ⟨O,hO,hf⟩ := hv.local_law _ hl
    obtain ⟨P,hP,hg⟩ := hb' _ hl
    refine ⟨O ∩ P,inter_mem hO hP,?_⟩
    intro x hx y hy z hz
    have ha : a x y * a y z = k x y z * a x z := by
      apply Additive.ofMul.injective
      change b x y + b y z = c x y z + b x z
      rw [← hg _ hx.2 _ hy.2 _ hz.2,d]
      abel
    have hcent (g : Q) : g * (a y z).val⁻¹ = (a y z).val⁻¹ * g :=
      Subgroup.mem_center_iff.mp ((Subgroup.center Q).inv_mem (hcen (a y z).property)) g
    have hm : (a x y).val⁻¹ * (a y z).val⁻¹ * (k x y z).val = (a x z).val⁻¹ := by
      rw [← mul_inv_rev,Subgroup.mem_center_iff.mp (hcen (a x y).property) (a y z).val,
        ← Subgroup.coe_mul,ha,Subgroup.coe_mul,mul_inv_rev,inv_mul_cancel_right]
    unfold t
    rw [mul_assoc (a x y).val⁻¹ (s x y),← mul_assoc (s x y),hcent,
      mul_assoc (a y z).val⁻¹,← mul_assoc,← he hf hx.1 hy.1 hz.1,← mul_assoc,hm]
  · intro x y
    unfold t
    rw [map_mul,map_inv,show p (a x y).val = 1 from (a x y).property,inv_one,one_mul,hs]
  intro x hx
  obtain ⟨O,hO,hf⟩ := hr _ hx
  refine ⟨O ∩ (B ∩ U),inter_mem hO self_mem_nhdsWithin,?_⟩
  intro y hy z hz
  have ha : a y z = 1 := congrArg Additive.toMul (hfix _ hy.2.1 _ hz.2.1)
  unfold t s
  rw [ha,Subgroup.coe_one,inv_one,one_mul,if_pos (hf _ hy.1 _ hz.1)]

theorem Cylinder.lift (h : Cylinder U V B) (p : Q →* K) (hp : Function.Surjective p)
    (hcen : p.ker ≤ Subgroup.center Q) {v : X → X → K} (hv : Flat U v)
    {u : X → X → Q} (hu : Flat (B ∩ U) u)
    (hr : Agree (B ∩ U) v (fun x y => p (u x y))) :
    ∃ t : X → X → Q, Flat U t ∧ (∀ x y, p (t x y) = v x y) ∧ Agree (B ∩ U) t u :=
  lift_general (fun hn hc hz => h.primitive hn hc hz) p hp hcen hv hu hr

theorem Cylinder.extend (h : Cylinder U V B) {f : X → X → G}
    (hf : Flat (B ∩ U) f) (n : ℕ) :
    ∃ t : X → X → Stage G n, Flat U t ∧ Agree (B ∩ U) t (fun x y => quot G n (f x y)) := by
  induction n with
  | zero =>
    refine ⟨1,⟨fun _ => rfl,fun _ _ => ⟨univ,univ_mem,fun _ _ _ _ _ _ => one_mul _⟩⟩,?_⟩
    exact fun _ _ => ⟨univ,univ_mem,fun _ _ _ _ => (Orr.Wirtinger.quot_zero _).symm⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    let p := down G (Nat.le_succ n)
    have hc : p.ker ≤ Subgroup.center (Stage G (n+1)) := by
      unfold p
      rw [stage_down_ker]
      intro x hx
      exact Subgroup.mem_center_iff.mpr fun y => (central_last (nil_stage _ _) hx y).symm.eq
    obtain ⟨s,hs,_,ha⟩ := h.lift p (stage_down_surjective G _) hc ht (hf.map (quot G (n+1))) he
    exact ⟨s,hs,ha⟩

end Parafree.Pro.Homology.Transport

end
