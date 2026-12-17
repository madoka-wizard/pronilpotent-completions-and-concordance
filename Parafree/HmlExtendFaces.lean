module

public import Parafree.HmlContractible
public import Parafree.HmlPiThree
public import Parafree.HmlHigher
public import Parafree.HmlHurewicz
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The obstruction to filling a matching family in a connected simplicial group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

/-- The entries above the dimension are ignored. -/
def Matches (v : ℕ → Y (n+1)) : Prop :=
  ∀ i j, i ≤ j → j ≤ n+1 → d i (v (j+1)) = d j (v i)

/-- The class of the discrepancy at the missing face of the zeroth horn. -/
def Value (v : ℕ → Y (n+1)) (c : GroupAt Y n) : Prop :=
  ∃ w : Y (n+2), (∀ i, i ≤ n+1 → d (i+1) w = v (i+1)) ∧
    q (v 0 * (d 0 w)⁻¹) = c.toMul.val

variable {v u : ℕ → Y (n+1)} {a b : GroupAt Y n}

theorem Matches.exists_value (h : Matches v) : ∃ c, Value v c := by
  obtain ⟨w,hw⟩ := fill (X := Y) (n := n) (k := 0) (f := v) (Nat.zero_le _)
    (fun i j hi hj _ _ => h i j hi hj)
  have he (i : ℕ) (hi : i ≤ n+1) : d (i+1) w = v (i+1) := hw _ (by omega) (by omega)
  have hz : v 0 * (d 0 w)⁻¹ ∈ Z Y (n+1) := by
    apply mem_Z.mpr
    intro i hi
    rw [map_mul,map_inv,← dd (Nat.zero_le i),he _ hi,h 0 i (Nat.zero_le _) hi,mul_inv_cancel]
  exact ⟨Additive.ofMul (cls ⟨_,hz⟩),w,he,rfl⟩

theorem Value.formula (h : Value v a) {w : Y (n+2)}
    (hw : ∀ i, i ≤ n+1 → d (i+1) w = v (i+1)) :
    q (v 0 * (d 0 w)⁻¹) = a.toMul.val := by
  obtain ⟨x,hx,he⟩ := h
  have hb : d 0 w * (d 0 x)⁻¹ ∈ B Y (n+1) := by
    refine mem_B.mpr ⟨w*x⁻¹,fun i hi => ?_,by rw [map_mul,map_inv]⟩
    rw [map_mul,map_inv,hw _ hi,hx _ hi,mul_inv_cancel]
  have hh := q_one.mpr hb
  rw [map_mul,map_inv,mul_inv_eq_one] at hh
  rw [← he,map_mul,map_mul,map_inv,hh,map_inv]

theorem Value.unique (ha : Value v a) (hb : Value v b) : a = b := by
  obtain ⟨x,hx,he⟩ := hb
  exact Additive.toMul.injective (Subtype.ext ((ha.formula hx).symm.trans he))

theorem Value.congr (ha : Value v a) (he : ∀ i, i ≤ n+2 → v i = u i) :
    Value u a := by
  obtain ⟨w,hw,h⟩ := ha
  exact ⟨w,fun i hi => (hw i hi).trans (he _ (by omega)),by rw [← he 0 (Nat.zero_le _),h]⟩

theorem Value.mul (p : Paths Y) (ha : Value v a) (hb : Value u b) :
    Value (fun i => v i * u i) (a+b) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hf⟩ := hb
  refine ⟨x*y,fun i hi => by rw [map_mul,hx _ hi,hy _ hi],?_⟩
  obtain ⟨z,hz⟩ := cls_surj b.toMul
  change q _ = a.toMul.val * b.toMul.val
  have hq : q z.val = b.toMul.val := congrArg Subtype.val hz
  have e : v 0 * u 0 * (d 0 (x*y))⁻¹ = v 0 * (u 0 * (d 0 y)⁻¹) * (d 0 x)⁻¹ := by
    rw [map_mul,mul_inv_rev]
    simp only [mul_assoc]
  rw [e,map_mul,map_mul,hf,← he,map_mul,map_inv,← hq,mul_assoc,mul_assoc,
    (central p z (d 0 x)).inv_left.eq]

theorem Value.boundary (w : Y (n+2)) (h : ∀ i, i ≤ n+2 → d i w = v i) :
    Value v 0 :=
  ⟨w,fun i hi => h _ (by omega),by rw [h _ (Nat.zero_le _),mul_inv_cancel,map_one]; rfl⟩

theorem Value.fill (h : Value v 0) : ∃ w : Y (n+2), ∀ i, i ≤ n+2 → d i w = v i := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨x,hx,h0⟩ := mem_B.mp (q_one.mp he)
  refine ⟨x*w,?_⟩
  rintro (_|i) hi
  · rw [map_mul,h0,inv_mul_cancel_right]
  · rw [map_mul,hx _ (by omega),one_mul,hw _ (by omega)]

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Alternating sums and boundaries of compatible families
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

def cl (z : Z Y (n+1)) : GroupAt Y n := Additive.ofMul (cls z)

@[simp] theorem cl_one : cl (1 : Z Y (n+1)) = 0 := congrArg Additive.ofMul (map_one cls)
theorem cl_mul (x y : Z Y (n+1)) : cl (x*y) = cl x + cl y :=
  congrArg Additive.ofMul (map_mul cls _ _)

theorem cl_inv (x : Z Y (n+1)) : cl x⁻¹ = -cl x :=
  congrArg Additive.ofMul (map_inv cls _)

theorem val_degeneracy {k : ℕ} (hk : k ≤ n+1) (x : Z Y (n+1)) :
    ∃ z : ℕ → Z Y (n+1), (∀ i, i ≤ n+2 → d i (s k x.val) = (z i).val) ∧
      (∀ i, k+1 < i → z i = 1) ∧ z (k+1) = x ∧ alt (n+3) (fun i => cl (z i)) = 0 := by
  let z (i : ℕ) := if i = k ∨ i = k+1 then x else 1
  refine ⟨z,?_,fun i hi => if_neg (by omega),if_pos (.inr rfl),?_⟩
  · intro i hi
    by_cases h : i = k
    · subst i; rw [ds hk,show z k = x from if_pos (.inl rfl)]
    by_cases h' : i = k+1
    · subst i; rw [ds' hk,show z (k+1) = x from if_pos (.inr rfl)]
    rw [show z i = 1 from if_neg (by omega)]
    by_cases ht : i < k
    · exact lower_deg x.property ht hk
    cases i with
    | zero => omega
    | succ i => exact upper_deg x.property (by omega : k < i) (by omega)
  · let g : ℕ → GroupAt Y n := fun _ => 0
    have hh : alt (n+3) (fun i => cl (z i)) + alt (n+2) g = (-1 : ℤ)^k • g k := by
      apply alt_degen (by omega : k < n+2)
      · intro j hj
        rw [show z j = 1 from if_neg (by omega),cl_one]
      · exact fun _ _ => rfl
      · rw [show z k = x from if_pos (.inl rfl),show z (k+1) = x from if_pos (.inr rfl)]
      · intro j hj _
        rw [show z (j+1) = 1 from if_neg (by omega),cl_one]
    rwa [alt_vanish (f := g) (fun _ _ => rfl),add_zero,show g k = 0 from rfl,smul_zero] at hh

theorem spheres_aux (p : Paths Y) (z : ℕ → Z Y (n+1)) (a : GroupAt Y n)
    (h : Value (fun i => (z i).val) a) {k : ℕ} (hk : k ≤ n+2)
    (ht : ∀ i, k < i → i ≤ n+2 → z i = 1) :
    alt (n+3) (fun i => cl (z i)) = a := by
  induction k generalizing z with
  | zero =>
    rw [alt_first (fun i hi => by rw [ht _ (by omega) (by omega),cl_one])]
    have hh := h.formula (w := 1) (fun i hi => by rw [ht _ (by omega) (by omega),map_one]; rfl)
    rw [map_one,inv_one,mul_one] at hh
    exact Additive.toMul.injective (Subtype.ext hh)
  | succ k ih =>
    obtain ⟨w,hw,ht',he,ha⟩ := val_degeneracy (by omega : k ≤ n+1) (z (k+1))
    have hb : Value (fun i => ((w i)⁻¹).val) 0 :=
      Value.boundary (s k (z (k+1)).val)⁻¹ (fun i hi => by rw [map_inv,hw _ hi]; rfl)
    have hc := h.mul p hb
    rw [add_zero] at hc
    have hd := ih (fun i => z i * (w i)⁻¹) hc (by omega) (by
      intro i hi hi'
      by_cases he' : i = k+1
      · rw [he',he,mul_inv_cancel]
      rw [ht _ (by omega) hi',ht' _ (by omega),inv_one,one_mul])
    simp only [cl_mul,cl_inv,← sub_eq_add_neg,alt_sub,ha,sub_zero] at hd
    exact hd

theorem Value.spheres {z : ℕ → Z Y (n+1)} {a : GroupAt Y n}
    (h : Value (fun i => (z i).val) a) (p : Paths Y) :
    alt (n+3) (fun i => cl (z i)) = a :=
  spheres_aux p z a h le_rfl (fun _ _ _ => by omega)

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## The alternating obstruction identity for the boundary of a simplex
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

theorem Value.cocycle (p : Paths Y) (v : ℕ → ℕ → Y (n+1)) (a : ℕ → GroupAt Y n)
    (hv : ∀ i, Value (v i) (a i))
    (h : ∀ i j, i ≤ j → j ≤ n+2 → v (j+1) i = v i j) :
    alt (n+4) a = 0 := by
  have hv0 := hv 0
  choose w hw he using hv
  have hc : Compatible 0 w := by
    intro i j hi hj hi' _
    cases i with
    | zero => contradiction
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [hw _ _ (by omega),hw _ _ (by omega),h _ _ hi (by omega)]
  obtain ⟨y,hy⟩ := Kan.fill (Nat.zero_le _) hc
  let c (i : ℕ) := v (i+1) 0 * (d 0 (w (i+1)))⁻¹
  have hz (i : ℕ) : c i ∈ Z Y (n+1) := by
    obtain ⟨z,hz⟩ := cls_surj (a (i+1)).toMul
    exact cycles_of_eq ((he _).trans (congrArg Subtype.val hz).symm) z.property
  let z (i : ℕ) : Z Y (n+1) := ⟨c i,hz i⟩
  have hu : Value (fun i => (d i (d 0 y))⁻¹) 0 :=
    Value.boundary (d 0 y)⁻¹ (fun i _ => map_inv _ _)
  have he' : Value (fun i => (z i).val) (a 0) := by
    have hh := hv0.mul p hu
    rw [add_zero] at hh
    apply hh.congr
    intro i hi
    rw [← dd (Nat.zero_le i),hy _ (by omega) (by omega),← h 0 i (Nat.zero_le _) hi]
  rw [alt_tail,sub_eq_zero,← he'.spheres p]
  exact alt_eq fun i _ => Additive.toMul.injective (Subtype.ext (he _))

variable {G : Type} [Group G]

/-- Pull back the obstruction along a family of homomorphisms. -/
theorem cochain (p : Paths Y) (v : ℕ → G →* Y (n+1))
    (h : ∀ x, Matches (fun i => v i x)) :
    ∃ a : Ab G →+ GroupAt Y n, ∀ x, Value (fun i => v i x) (a (ab x)) := by
  choose a ha using fun x => (h x).exists_value
  have hadd (x y : G) : a (x*y) = a x + a y :=
    (ha _).unique (((ha x).mul p (ha y)).congr (fun i _ => (map_mul _ x y).symm))
  let t : G →* Multiplicative (GroupAt Y n) :=
    { toFun := fun x => Multiplicative.ofAdd (a x)
      map_one' := by
        have h1 := hadd 1 1
        rw [one_mul] at h1
        exact congrArg Multiplicative.ofAdd (add_left_cancel ((add_zero (a 1)).trans h1)).symm
      map_mul' x y := congrArg Multiplicative.ofAdd (hadd x y) }
  exact ⟨abHomEquiv _ _ t,fun x => by rw [abHomEquiv_apply]; exact ha _⟩

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Solving cochain equations for a free Moore complex
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

/-- The properties of the source used in the obstruction argument. -/
structure Moore (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] where
  paths : Paths X
  free : ∀ i, Module.Free ℤ (Ab (X i))
  first : Module.Free ℤ (GroupAt X 0)
  high : ∀ i, 1 ≤ i → ExactAt X i

variable (M : Moore X) {D : Type} [AddCommGroup D]

include M in
theorem splitting (n : ℕ) :
    ∃ t : Ab (X (n+1)) →+ Ab (X (n+2)), ∀ x,
      bd X (n+1) (t (bd X (n+1) x)) = bd X (n+1) x := by
  let _ := M.free n
  let _ := M.free (n+1)
  cases n with
  | succ n => exact partial_bd (M.high (n+1) (by omega))
  | zero =>
    let _ := M.first
    let a := Coeff.overZ (bd X 1)
    let f := (Coeff.overZ (bd X 0)).prod (Coeff.overZ M.paths.toClass)
    have hf : Module.Free ℤ f.range := sub_free f.range.subtype f.range.injective_subtype
    have he (y : Ab (X 1)) : f.rangeRestrict y = 0 ↔ y ∈ a.range := by
      constructor
      · intro hy
        have h : (bd X 0 y,M.paths.toClass y) = (0,0) := congrArg Subtype.val hy
        exact M.paths.toClass_kernel (congrArg Prod.fst h) (congrArg Prod.snd h)
      · rintro ⟨x,rfl⟩
        exact Subtype.ext (Prod.ext (bd_bd x) (M.paths.toClass_bd x))
    obtain ⟨t,ht⟩ := Coeff.split_aux a f.rangeRestrict f.surjective_rangeRestrict he
    exact ⟨t.toAddMonoidHom,ht⟩

include M in
theorem primitive (f : Ab (X (n+2)) →+ D) (hf : ∀ x, f (bd X (n+2) x) = 0) :
    ∃ b : Ab (X (n+1)) →+ D, ∀ x, b (bd X (n+1) x) = f x := by
  obtain ⟨t,ht⟩ := splitting M n
  refine ⟨f.comp t,fun x => ?_⟩
  rw [AddMonoidHom.comp_apply,← sub_eq_zero,← map_sub]
  obtain ⟨y,hy⟩ := M.high (n+1) (by omega) _ (show bd X (n+1) (t (bd X (n+1) x) - x) = 0 by
    rw [map_sub,ht,sub_self])
  rw [← hy,hf]

theorem primitive_one (p : Paths X) (f : Ab (X 1) →+ D) (hf : ∀ x, f (bd X 1 x) = 0)
    (hz : ∀ z : Z X 1, f (ab z.val) = 0) :
    ∃ b : Ab (X 0) →+ D, ∀ x, b (bd X 0 x) = f x := by
  let t := abMap p.up
  have ht (x : Ab (X 0)) : bd X 0 (t x) = x := by
    obtain ⟨x,rfl⟩ := ab_surjective x
    simp only [t,abMap_apply,bd_ab,alt_tail,alt_zero,sub_zero,p.left,p.right,ab_one]
  refine ⟨f.comp t,fun x => ?_⟩
  let y := t (bd X 0 x) - x
  obtain ⟨z,he⟩ := cls_surj (p.toClass y).toMul
  obtain ⟨v,hv⟩ := p.toClass_kernel (z := y - ab z.val)
    (by rw [map_sub,bd_cycle z.property,sub_zero]; simp only [y,map_sub,ht,sub_self])
    (by rw [map_sub,p.toClass_ab,p.transport_cycle,he]; exact sub_self _)
  have hu := hf v
  rw [hv,map_sub,hz,sub_zero] at hu
  rw [AddMonoidHom.comp_apply,← sub_eq_zero,← map_sub]
  exact hu

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Changing a lift by a spherical cochain
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable {G : Type} [Group G]

def Changed (u v : G →* Y (n+1)) (a : Ab G →+ GroupAt Y n) : Prop :=
  ∀ x, ∃ z : Z Y (n+1), v x = z.val * u x ∧ cl z = a (ab x)

theorem Changed.faces {u v : G →* Y (n+1)} {a : Ab G →+ GroupAt Y n}
    (h : Changed u v a) (i : ℕ) (hi : i ≤ n+1) (x : G) : d i (v x) = d i (u x) := by
  obtain ⟨z,hz,_⟩ := h x
  rw [hz,map_mul,mem_Z.mp z.property _ hi,one_mul]

theorem patch [IsFreeGroup G] (p : Paths Y) (u : G →* Y (n+1)) (a : Ab G →+ GroupAt Y n) :
    ∃ v, Changed u v a ∧ (a = 0 → v = u) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨u,fun x => ⟨1,(one_mul _).symm,cl_one⟩,fun _ => rfl⟩
  choose z hz using fun x : G => cls_surj (a (ab x)).toMul
  let t (x : G) := (z x).val * u x
  let v := IsFreeGroup.lift fun j : IsFreeGroup.Generators G => t (IsFreeGroup.of j)
  have he (x : G) : q (z x).val = (a (ab x)).toMul.val := congrArg Subtype.val (hz x)
  let r : G →* ModB Y (n+1) :=
    { toFun := fun x => q (t x)
      map_one' := by
        change q ((z 1).val * u 1) = 1
        rw [map_mul,he,ab_one,map_zero,map_one,map_one,mul_one]
        rfl
      map_mul' x y := by
        simp only [t,map_mul]
        rw [mul_assoc,← mul_assoc (q (u x)),(central p (z y) (u x)).eq]
        simp only [he,ab_mul,map_add]
        change _ * _ * (_ * _) = _ * (_ * _ * _)
        simp only [mul_assoc] }
  have eq : q.comp v = r := by
    apply IsFreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,show v = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    rfl
  refine ⟨v,fun x => ?_,fun h => (ha h).elim⟩
  have hh : q (v x * (u x)⁻¹) = q (z x).val := by
    have hq : q (v x) = q ((z x).val * u x) := DFunLike.congr_fun eq x
    rw [map_mul,hq,map_mul,map_inv,mul_inv_cancel_right]
  exact ⟨⟨_,cycles_of_eq hh (z x).property⟩,by simp,
    Additive.toMul.injective (Subtype.ext (hh.trans (he x)))⟩

theorem change_value (p : Paths Y) (u v : ℕ → Y (n+1)) (a : ℕ → GroupAt Y n)
    (h : ∀ i, ∃ z : Z Y (n+1), v i = z.val * u i ∧ cl z = a i)
    {c : GroupAt Y n} (hu : Value u c) :
    Value v (alt (n+3) a + c) := by
  choose z hz he using h
  have hm : Matches (fun i => (z i).val) := fun i j hi hj => by
    rw [mem_Z.mp (z _).property _ (hi.trans hj),mem_Z.mp (z _).property _ hj]
  obtain ⟨b,hb⟩ := hm.exists_value
  have heq : alt (n+3) a = b := (alt_eq fun i _ => (he i).symm).trans (hb.spheres p)
  rw [heq]
  exact (hb.mul p hu).congr fun i _ => (hz i).symm

theorem full_lift [IsFreeGroup G] (v : ℕ → G →* Y (n+1))
    (h : ∀ x, Value (fun i => v i x) 0) :
    ∃ u : G →* Y (n+2), ∀ i, i ≤ n+2 → ∀ x, d i (u x) = v i x := by
  choose t ht using fun x => (h x).fill
  let u := IsFreeGroup.lift fun j : IsFreeGroup.Generators G => t (IsFreeGroup.of j)
  refine ⟨u,fun i hi => ?_⟩
  have he : (d i).comp u = v i := by
    apply IsFreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,show u = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    exact ht _ i hi
  exact DFunLike.congr_fun he

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Extending a prescribed map on the first homotopy group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

/-- Face preserving maps are sufficient for comparison on Moore cycles. -/
structure Semi (X Y : ℕ → Type) [∀ i, Group (X i)] [∀ i, Group (Y i)]
    [Simplicial X] [Simplicial Y] where
  map (n : ℕ) : X n →* Y n
  comm {n : ℕ} (i : ℕ) (hi : i ≤ n+1) (x : X (n+1)) :
    d i (map (n+1) x) = map n (d i x)

namespace Semi

variable {W : ℕ → Type} [∀ i, Group (W i)] [Simplicial W]

def ofMorph (f : Morph X Y) : Semi X Y :=
  ⟨f.map,fun i _ x => (f.face i x).symm⟩

def comp (g : Semi Y W) (f : Semi X Y) : Semi X W where
  map n := (g.map n).comp (f.map n)
  comm i hi x := by rw [MonoidHom.comp_apply,g.comm i hi,f.comm i hi]; rfl

def sphere (f : Semi X Y) (z : Z X (n+1)) : Z Y (n+1) :=
  ⟨f.map (n+1) z.val,mem_Z.mpr fun i hi => by rw [f.comm i hi,mem_Z.mp z.property i hi,map_one]⟩

def On (f : Semi X Y) (t : GroupAt X 0 →+ GroupAt Y 0) : Prop :=
  ∀ z : Z X 1, cl (f.sphere z) = t (cl z)

end Semi

def Along (f : X n →* Y n) (g : X (n+1) →* Y (n+1)) : Prop :=
  ∀ i, i ≤ n+1 → ∀ x, d i (g x) = f (d i x)

theorem initial [IsFreeGroup (X 1)] [IsFreeGroup (X 2)] (p : Paths X) (r : Paths Y)
    (t : GroupAt X 0 →+ GroupAt Y 0) :
    ∃ (u : X 1 →* Y 1) (v : X 2 →* Y 2), Along 1 u ∧ Along u v ∧
      ∀ z : Z X 1, q (u z.val) = (t (cl z)).toMul.val := by
  let a := t.comp p.toClass
  obtain ⟨w,hw,_⟩ := patch (G := X 1) r 1 a
  choose z hz ht using hw
  have he (x : X 1) : w x = (z x).val := (hz x).trans (mul_one _)
  have hc : Along 1 w := fun i hi x => (congrArg (d i) (he x)).trans
    (mem_Z.mp (z x).property i hi)
  have hb (x : X 2) : Value (fun i => (w.comp (d i)) x) 0 := by
    have hm : Matches (fun i => w (d i x)) := by
      intro i j hi hj
      rw [hc _ (hi.trans hj),hc _ hj]
      rfl
    obtain ⟨b,hb⟩ := hm.exists_value
    have hv : Value (fun i => (z (d i x)).val) b := hb.congr (fun _ _ => he _)
    have hh := hv.spheres r
    simp only [ht] at hh
    change cob (fun y => a (ab y)) x = b at hh
    rw [is_cocy_ab,show a = t.comp p.toClass from rfl,AddMonoidHom.comp_apply,p.toClass_bd,map_zero] at hh
    exact hh.symm ▸ hb
  obtain ⟨v,hv⟩ := full_lift _ hb
  refine ⟨w,v,hc,hv,fun x => ?_⟩
  have h := ht x.val
  rw [show a = t.comp p.toClass from rfl,AddMonoidHom.comp_apply,p.toClass_ab,p.transport_cycle] at h
  rw [he]
  exact congrArg (fun y : GroupAt Y 0 => y.toMul.val) h

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Inductive comparison along faces in all dimensions
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable [∀ i, IsFreeGroup (X i)] (M : Moore X) (p : Paths Y)

include M p

theorem next_faces {u : X (n+1) →* Y (n+1)} {v : X (n+2) →* Y (n+2)}
    (h : Along u v) :
    ∃ (v' : X (n+2) →* Y (n+2)) (w : X (n+3) →* Y (n+3)), Along u v' ∧ Along v' w := by
  let b (i : ℕ) := v.comp (d (X := X) (n := n+2) i)
  have hc (x : X (n+3)) : Matches (fun i => b i x) := by
    intro i j hi hj
    change d i (v (d (j+1) x)) = d j (v (d i x))
    rw [h _ (hi.trans hj), h _ hj,dd hi]
  obtain ⟨a,ha⟩ := cochain p b hc
  have he (z : Ab (X (n+4))) : a (bd X (n+3) z) = 0 := by
    obtain ⟨x,rfl⟩ := ab_surjective z
    rw [bd_ab,map_alt]
    apply Value.cocycle p (fun j i => b i (d j x)) _ (fun j => ha (d j x))
    intro i j hi _
    exact congrArg v (dd hi x)
  obtain ⟨g,hg⟩ := primitive M a he
  obtain ⟨v',hv',_⟩ := patch p v (-g)
  have hn (x : X (n+3)) : Value (fun i => (v'.comp (d i)) x) 0 := by
    have hu := change_value p (fun i => b i x) (fun i => v' (d i x))
      (fun i => (-g) (ab (d i x))) (fun _ => hv' _) (ha x)
    change Value _ (cob (fun y => (-g) (ab y)) x + _) at hu
    rw [is_cocy_ab,AddMonoidHom.neg_apply,hg,neg_add_cancel] at hu
    exact hu
  obtain ⟨w,hw⟩ := full_lift _ hn
  exact ⟨v',w,fun i hi x => (hv'.faces _ hi x).trans (h _ hi x),hw⟩

theorem semi_exists (t : GroupAt X 0 →+ GroupAt Y 0) : ∃ f : Semi X Y, f.On t := by
  obtain ⟨u,v,hu,hv,he⟩ := initial M.paths p t
  let A (i : ℕ) := {u : X (i+1) →* Y (i+1) // ∃ v, Along u v}
  have hw (i : ℕ) (u : A i) : ∃ v : A (i+1), Along u.val v.val := by
    obtain ⟨_,h⟩ := u.property
    obtain ⟨v,w,hv,hw⟩ := next_faces M p h
    exact ⟨⟨v,w,hw⟩,hv⟩
  choose s hs using hw
  let r (i : ℕ) := Nat.rec (motive := A) (⟨u,v,hv⟩ : A 0) s i
  let w : (i : ℕ) → X i →* Y i
    | 0 => 1
    | i+1 => (r i).val
  have hc (i : ℕ) : Along (w i) (w (i+1)) := by
    cases i with
    | zero => exact hu
    | succ i => exact hs i (r i)
  exact ⟨⟨w,fun {i} => hc i⟩,fun z => Additive.toMul.injective (Subtype.ext (he z))⟩

end Comparison

end Parafree.Pro.Homology.Kan

end
