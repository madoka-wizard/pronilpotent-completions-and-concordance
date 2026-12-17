module

public import Parafree.HmlCofiber
public import Parafree.HmlHurewicz
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Parafree.HmlSpaceGroups
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj
public import Parafree.HmlContractible
public import Parafree.HmlBarMap
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Unnormalized integral chains and their first degeneracy
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shape

open FreeAbelianGroup

variable (S : Shape) {m n : ℕ}

/-- Unnormalized simplicial chains. -/
abbrev Chains (n : ℕ) := FreeAbelianGroup (S.obj n)
abbrev omitAt (i : ℕ) : S.obj (n+1) → S.obj n := S.pull _ (skip_valid _ i)

def dropAt (i : ℕ) : S.Chains (n+1) →+ S.Chains n := lift (of ∘ S.omitAt i)
def repeatFirst : S.Chains n →+ S.Chains (n+1) := lift (of ∘ S.duplicate)

@[simp] theorem dropAt_of (i : ℕ) (x : S.obj (n+1)) :
    S.dropAt i (of x) = of (S.omitAt i x) := lift_apply_of _ x

@[simp] theorem repeat_of (x : S.obj n) : S.repeatFirst (of x) = of (S.duplicate x) :=
  lift_apply_of _ x

theorem drop_drop {i j : ℕ} (h : i ≤ j) (x : S.Chains (n+2)) :
    S.dropAt i (S.dropAt (j+1) x) = S.dropAt j (S.dropAt i x) := by
  suffices hh : (S.dropAt (n := n) i).comp (S.dropAt (j+1)) =
      (S.dropAt j).comp (S.dropAt i) from DFunLike.congr_fun hh x
  apply lift_ext
  intro a
  simp only [AddMonoidHom.comp_apply,dropAt_of,omitAt,S.trans]
  apply congrArg of
  apply S.congr
  intro k hk
  simp only [Function.comp_apply,skip]
  split_ifs <;> omega

theorem omit_duplicate {i : ℕ} (hi : i ≤ 1) (x : S.obj n) :
    S.omitAt i (S.duplicate x) = x := by
  rw [omitAt,duplicate,S.trans]
  refine Eq.trans ?_ (S.ident x)
  apply S.congr
  intro k hk
  simp only [Function.comp_apply,skip,dup,id_eq]
  split_ifs <;> omega

theorem drop_repeat {i : ℕ} (hi : i ≤ 1) (x : S.Chains n) :
    S.dropAt i (S.repeatFirst x) = x := by
  suffices hh : (S.dropAt (n := n) i).comp S.repeatFirst = AddMonoidHom.id _ from
    DFunLike.congr_fun hh x
  apply lift_ext
  intro a
  rw [AddMonoidHom.comp_apply,repeat_of,dropAt_of,S.omit_duplicate hi]
  rfl

theorem drop_repeat_pos {j : ℕ} (hj : 0 < j) (x : S.Chains (n+1)) :
    S.dropAt (j+1) (S.repeatFirst x) = S.repeatFirst (S.dropAt j x) := by
  suffices hh : (S.dropAt (n := n+1) (j+1)).comp S.repeatFirst =
      S.repeatFirst.comp (S.dropAt j) from DFunLike.congr_fun hh x
  apply lift_ext
  intro a
  simp only [AddMonoidHom.comp_apply,dropAt_of,repeat_of,omitAt,duplicate,S.trans]
  apply congrArg of
  apply S.congr
  intro k hk
  simp only [Function.comp_apply,skip,dup]
  split_ifs <;> omega

def D (n : ℕ) : S.Chains (n+1) →+ S.Chains n :=
  AddMonoidHom.mk' (fun x => alt (n+2) fun i => S.dropAt i x)
    (fun x y => by simp only [map_add,alt_add])

theorem D_apply (x : S.Chains (n+1)) : S.D n x = alt (n+2) (fun i => S.dropAt i x) := rfl

theorem D_D (x : S.Chains (n+2)) : S.D n (S.D (n+1) x) = 0 := by
  rw [D_apply (n := n+1),map_alt]
  exact alt_twice (fun i j => S.dropAt i (S.dropAt j x)) (fun _ _ h => S.drop_drop h x) (n+2)

theorem homotopy (x : S.Chains (n+1)) :
    S.D (n+1) (S.repeatFirst x) + S.repeatFirst (S.D n x) = S.repeatFirst (S.dropAt 0 x) := by
  rw [D_apply,D_apply,map_alt]
  simpa only [pow_zero,one_smul] using alt_degen
    (f := fun i => S.dropAt i (S.repeatFirst x)) (g := fun j => S.repeatFirst (S.dropAt j x))
    (by omega : 0 < n+2) (fun _ h => by omega) (fun _ h => by omega)
    ((S.drop_repeat (show 0 ≤ 1 by decide) x).trans (S.drop_repeat le_rfl x).symm)
    (fun _ hj _ => S.drop_repeat_pos hj x)

end Shape

end Parafree.Pro.Homology.Kan

end

/-!
## Abelianization of the free loop group as a chain retract
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shape

open FreeAbelianGroup

variable (S : Shape) {m n : ℕ}

theorem face_letter_zero (x : S.obj (n+2)) :
    d (X := S.Loops) 0 (S.letter x) =
      S.letter (S.omitAt 1 x) * (S.letter (S.omitAt 0 x))⁻¹ := by
  have ha : S.pull _ (lead₀ (skip_valid n 0)) x = S.omitAt 1 x := by
    apply S.congr
    intro k hk
    cases k <;> simp [lead,skip]
  have hb : S.pull _ (lead₁ (skip_valid n 0)) x = S.omitAt 0 x := by
    apply S.congr
    intro k hk
    cases k <;> simp [lead,skip]
  exact (S.universal.natural (skip_valid n 0) x).trans
    (congrArg₂ (· * ·) (congrArg S.letter ha) (congrArg Inv.inv (congrArg S.letter hb)))

theorem face_letter_pos (j : ℕ) (x : S.obj (n+2)) :
    d (X := S.Loops) (j+1) (S.letter x) = S.letter (S.omitAt (j+2) x) := by
  have ha : S.pull _ (lead₀ (skip_valid n (j+1))) x = S.omitAt (j+2) x := by
    apply S.congr
    intro k hk
    cases k <;> simp only [lead,skip] <;> split_ifs <;> omega
  have hb : S.pull _ (lead₁ (skip_valid n (j+1))) x =
      S.duplicate (S.omitAt 0 (S.omitAt (j+2) x)) := by
    rw [duplicate,omitAt,omitAt,S.trans,S.trans]
    apply S.congr
    intro k hk
    cases k <;> simp only [lead,Function.comp_apply,skip,dup] <;> split_ifs <;> omega
  refine (S.universal.natural (skip_valid n (j+1)) x).trans ?_
  change S.letter _ * (S.letter _)⁻¹ = _
  rw [ha,hb,erase,inv_one,mul_one]

def toWords (n : ℕ) : S.Chains (n+1) →+ Ab (S.Loops n) := lift (fun x => ab (S.letter x))

theorem toWords_of (x : S.obj (n+1)) : S.toWords n (of x) = ab (S.letter x) :=
  lift_apply_of _ x

def expand (n : ℕ) : Ab (S.Loops n) →+ S.Chains (n+1) :=
  abHomEquiv _ _ (FreeGroup.lift fun a : S.Letters n =>
    Multiplicative.ofAdd (of a.val - of (S.duplicate (S.omitAt 0 a.val))))

theorem expand_letter (x : S.obj (n+1)) :
    S.expand n (ab (S.letter x)) = of x - of (S.duplicate (S.omitAt 0 x)) := by
  by_cases hx : x ∈ Set.range (S.duplicate (n := n))
  · obtain ⟨y,rfl⟩ := hx
    rw [S.erase,ab_one,map_zero,omit_duplicate _ (show 0 ≤ 1 by decide),sub_self]
  rw [letter,dif_neg hx,expand,abHomEquiv_apply,FreeGroup.lift_apply_of]
  rfl

theorem expand_toWords (x : S.Chains (n+1)) :
    S.expand n (S.toWords n x) = x - S.repeatFirst (S.dropAt 0 x) := by
  suffices hh : (S.expand n).comp (S.toWords n) =
      AddMonoidHom.id _ - S.repeatFirst.comp (S.dropAt 0) from DFunLike.congr_fun hh x
  apply lift_ext
  intro a
  simp only [AddMonoidHom.comp_apply,toWords_of,expand_letter,AddMonoidHom.sub_apply,
    AddMonoidHom.id_apply,dropAt_of,repeat_of]

theorem toWords_onto : Function.Surjective (S.toWords n) := by
  intro u
  obtain ⟨x,rfl⟩ := ab_surjective u
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨0,by rw [map_zero,ab_one]⟩
  | of a => exact ⟨of a.val,by rw [toWords_of,letter_of]⟩
  | inv_of a _ => exact ⟨-of a.val,by rw [map_neg,toWords_of,letter_of,ab_inv]⟩
  | mul x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,ab_mul]⟩

theorem toWords_D (x : S.Chains (n+2)) :
    S.toWords n (S.D (n+1) x) = -bd S.Loops n (S.toWords (n+1) x) := by
  suffices hh : (S.toWords n).comp (S.D (n+1)) =
      -((bd S.Loops n).comp (S.toWords (n+1))) from DFunLike.congr_fun hh x
  apply lift_ext
  intro a
  change S.toWords n (S.D (n+1) (of a)) = -bd S.Loops n (S.toWords (n+1) (of a))
  rw [D_apply,map_alt,toWords_of,bd_ab,alt_tail (n+2),alt_tail (n+1),alt_tail (n+1)]
  simp only [dropAt_of,toWords_of,face_letter_zero,ab_mul,ab_inv,face_letter_pos]
  abel

theorem expand_D (x : Ab (S.Loops (n+1))) :
    S.D (n+1) (S.expand (n+1) x) = -S.expand n (bd S.Loops n x) := by
  obtain ⟨y,rfl⟩ := S.toWords_onto x
  rw [expand_toWords,← map_neg,← S.toWords_D,expand_toWords,map_sub,
    ← S.homotopy,← S.homotopy,map_add,D_D,D_D,map_zero,add_zero,zero_add]

theorem toWords_expand (x : Ab (S.Loops n)) :
    S.toWords n (S.expand n x) = x := by
  have hh : (S.toWords n).comp S.repeatFirst = 0 := by
    apply lift_ext
    intro a
    rw [AddMonoidHom.comp_apply,repeat_of,toWords_of,erase,ab_one]
    rfl
  obtain ⟨y,rfl⟩ := S.toWords_onto x
  rw [expand_toWords,map_sub,show S.toWords n (S.repeatFirst (S.dropAt 0 y)) = 0 from
    DFunLike.congr_fun hh _,sub_zero]

theorem lift_boundary {x : S.Chains (n+1)} (hx : S.D n x = 0)
    {w : Ab (S.Loops (n+1))} (hw : bd S.Loops n w = S.toWords n x) :
    ∃ y, S.D (n+1) y = x := by
  refine ⟨S.repeatFirst x - S.expand (n+1) w,?_⟩
  have hh := S.homotopy x
  rw [hx,map_zero,add_zero] at hh
  rw [map_sub,expand_D,hw,expand_toWords,hh]
  abel

end Shape

end Parafree.Pro.Homology.Kan

end

/-!
## Reduced simplicial homology and the degree two Hurewicz map
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shape

open FreeAbelianGroup

variable (S : Shape) {m n : ℕ}

def aug : S.Chains 0 →+ ℤ := lift (fun _ => 1)

def target (S : Shape) : ℕ → Type
  | 0 => ℤ
  | n+1 => S.Chains n

instance targetGroup (n : ℕ) : AddCommGroup (S.target n) := by
  cases n
  · exact inferInstanceAs (AddCommGroup ℤ)
  · exact inferInstanceAs (AddCommGroup (S.Chains _))

def boundary : (n : ℕ) → S.Chains n →+ S.target n
  | 0 => S.aug
  | n+1 => S.D n

theorem boundary_D (x : S.Chains (n+1)) : S.boundary n (S.D n x) = 0 := by
  cases n with
  | zero =>
    suffices he : S.aug.comp (S.D 0) = 0 from DFunLike.congr_fun he x
    apply lift_ext
    intro a
    change S.aug (S.D 0 (of a)) = 0
    simp [D_apply,alt_tail,aug]
  | succ n => exact S.D_D x

abbrev Cy (n : ℕ) := (S.boundary n).ker

def edges (n : ℕ) : S.Chains (n+1) →+ S.Cy n :=
  (S.D n).codRestrict (S.Cy n) (S.boundary_D (n := n))

/-- Reduced integral homology, indexed by the space dimension. -/
abbrev ReducedH (n : ℕ) := ↥(S.Cy n) ⧸ (S.edges n).range

abbrev project (n : ℕ) : S.Cy n →+ S.ReducedH n := QuotientAddGroup.mk' _

theorem project_zero {x : S.Cy n} : S.project n x = 0 ↔ ∃ y, S.D n y = x.val := by
  refine (QuotientAddGroup.eq_zero_iff (N := (S.edges n).range) x).trans ?_
  exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩,fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩

theorem trivial_of_boundaries (h : ∀ x : S.Cy n, ∃ y, S.D n y = x.val) :
    Subsingleton (S.ReducedH n) := by
  have he (z : S.ReducedH n) : z = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (S.edges n).range z
    exact (S.project_zero).mpr (h x)
  exact ⟨fun a b => (he a).trans (he b).symm⟩

theorem reduced_zero (h : S.Reduced) : Subsingleton (S.ReducedH 0) := by
  let z := h.1.some
  have hs := h.2
  let l : ℤ →+ S.Chains 0 := AddMonoidHom.mk' (fun r : ℤ => r • of z)
    (fun _ _ => add_smul _ _ _)
  have he : l.comp S.aug = AddMonoidHom.id _ := by
    apply lift_ext
    intro a
    change S.aug (of a) • of z = of a
    rw [aug,lift_apply_of,one_smul,Subsingleton.elim z a]
  apply S.trivial_of_boundaries
  intro x
  have hx : S.aug x.val = 0 := x.property
  refine ⟨0,?_⟩
  rw [map_zero,← show l (S.aug x.val) = x.val from DFunLike.congr_fun he x.val,hx,map_zero]

theorem reduced_one (h : Connected S.Loops) : Subsingleton (S.ReducedH 1) := by
  apply S.trivial_of_boundaries
  intro x
  obtain ⟨a,ha⟩ := ab_surjective (S.toWords 0 x.val)
  obtain ⟨b,hb,hb'⟩ := mem_B.mp (h a)
  exact S.lift_boundary x.property (w := ab b)
    ((bd_N (mem_N.mpr hb)).trans ((congrArg ab hb').trans ha))

theorem reduced_high (h : ExactAt S.Loops n) : Subsingleton (S.ReducedH (n+2)) := by
  apply S.trivial_of_boundaries
  intro x
  have hx : S.D (n+1) x.val = 0 := x.property
  have he := S.toWords_D x.val
  rw [hx,map_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  obtain ⟨w,hw⟩ := h _ he
  exact S.lift_boundary hx hw

def realizeTwo (p : Paths S.Loops) : S.Cy 2 →+ S.Positive 0 :=
  (p.toClass.comp (S.toWords 1)).comp (S.Cy 2).subtype

theorem realize_iff (p : Paths S.Loops) (x : S.Cy 2) :
    S.realizeTwo p x = 0 ↔ S.project 2 x = 0 := by
  have hx : S.D 1 x.val = 0 := x.property
  rw [project_zero]
  change p.toClass (S.toWords 1 x.val) = 0 ↔ _
  constructor
  · intro ht
    have hz := S.toWords_D x.val
    rw [hx,map_zero,eq_neg_iff_add_eq_zero,zero_add] at hz
    obtain ⟨w,hw⟩ := p.toClass_kernel hz ht
    exact S.lift_boundary hx hw
  · rintro ⟨w,hw⟩
    rw [← hw,S.toWords_D,map_neg,p.toClass_bd,neg_zero]

theorem realize_onto (p : Paths S.Loops) : Function.Surjective (S.realizeTwo p) := by
  intro a
  obtain ⟨z,hz⟩ := cls_surj a.toMul
  let y := S.expand 1 (ab z.val)
  have hy : S.D 1 y = 0 := by
    dsimp only [y]
    rw [S.expand_D,bd_cycle z.property,map_zero,neg_zero]
  refine ⟨⟨y,hy⟩,?_⟩
  change p.toClass (S.toWords 1 (S.expand 1 (ab z.val))) = a
  rw [S.toWords_expand,p.toClass_ab,p.transport_cycle,hz]
  rfl

theorem hurewicz (h : Connected S.Loops) : Nonempty (S.ReducedH 2 ≃+ S.Positive 0) := by
  obtain ⟨p⟩ := paths_of_connected h
  have ha : Function.Surjective (S.project 2) := QuotientAddGroup.mk'_surjective _
  let f := Coeff.descend (S.project 2) ha (S.realizeTwo p) (fun x => (S.realize_iff p x).mpr)
  have hf (x : S.Cy 2) : f (S.project 2 x) = S.realizeTwo p x := Coeff.descend_apply _ _ _ _ _
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y he
    obtain ⟨w,hw⟩ := ha (x-y)
    have hz : S.realizeTwo p w = 0 := by rw [← hf,hw,map_sub,he,sub_self]
    exact sub_eq_zero.mp (hw.symm.trans ((S.realize_iff p w).mp hz))
  · intro x
    obtain ⟨w,hw⟩ := S.realize_onto p x
    exact ⟨S.project 2 w,(hf w).trans hw⟩

end Shape

end Parafree.Pro.Homology.Kan

end

/-!
## A Moore space on the same simplicial set as the homotopy computation
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Morph

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)]
    [Simplicial X] [Simplicial Y] {n : ℕ}
    (f : Morph X Y) (g : Morph Y X)

theorem ab_bd (x : Ab (X (n+1))) :
    abMap (f.map n) (bd X n x) = bd Y n (abMap (f.map (n+1)) x) := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  simp only [bd_ab,map_alt,abMap_apply,f.face]

theorem ab_inverse (h : g.comp f = ident X) (x : Ab (X n)) :
    abMap (g.map n) (abMap (f.map n) x) = x := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  rw [abMap_apply,abMap_apply]
  change ab ((g.comp f).map n a) = _
  rw [h]
  rfl

theorem exact_retract (h : g.comp f = ident X) (he : ExactAt Y n) : ExactAt X n := by
  intro x hx
  obtain ⟨w,hw⟩ := he (abMap (f.map (n+1)) x) (by rw [← f.ab_bd,hx,map_zero])
  exact ⟨abMap (g.map (n+2)) w,by rw [← g.ab_bd,hw,f.ab_inverse g h]⟩

end Morph

namespace Cells

theorem orr_loop_connected (α : Type) [Finite α] : Connected (orr α).Loops := by
  intro x
  let z : Z (orr α).Loops 0 := ⟨x,Subgroup.mem_top _⟩
  have hh := (orr_groups α).2.1
  exact (cls_one (x := z)).mp (Subsingleton.elim _ _)

theorem orr_high (α : Type) (n : ℕ) (hn : 1 ≤ n) :
    ExactAt (orr α).Loops n :=
  (compare (canonical α)).exact_retract (reverse _) (reverse_compare _) (orr_exact α n hn)

/-- The integral Moore-space computation with the unnormalized chains
of the reduced simplicial set carrying the link maps. -/
theorem moore_space (α : Type) [Finite α] :
    (orr α).Reduced ∧ Subsingleton ((orr α).Homotopy 0) ∧
    Nonempty (Surface.second ℤ (P α) ≃+ (orr α).ReducedH 2) ∧
    ∀ n : ℕ, n ≠ 2 → Subsingleton ((orr α).ReducedH n) := by
  obtain ⟨hr,h,⟨e⟩,_⟩ := orr_groups α
  have hc := orr_loop_connected α
  obtain ⟨w⟩ := (orr α).hurewicz hc
  refine ⟨hr,h,⟨e.trans w.symm⟩,?_⟩
  rintro (_|(_|n)) hn
  · exact (orr α).reduced_zero hr
  · exact (orr α).reduced_one hc
  · exact (orr α).reduced_high (orr_high α n (by omega))

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## Translation of finite ordinal coordinates to the simplex category
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory CategoryTheory.ConcreteCategory

namespace OrdinalMaps

variable {a b c : SimplexCategory} {l m n : ℕ} {f g : ℕ → ℕ}

def clipIndex (a : SimplexCategory) (i : ℕ) : Fin (a.len+1) :=
  ⟨min i a.len,Nat.lt_succ_of_le (min_le_right _ _)⟩

def expand (u : a ⟶ b) (i : ℕ) := (u.toOrderHom (clipIndex a i)).val

theorem bounded (u : a ⟶ b) : Valid a.len b.len (expand u) := by
  constructor
  · intro i j hij
    exact u.toOrderHom.monotone (show clipIndex a i ≤ clipIndex a j from min_le_min_right _ hij)
  · exact Nat.le_of_lt_succ (u.toOrderHom _).isLt

def restrict (h : Valid m n f) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨f i.val,Nat.lt_succ_of_le (h.le (Nat.le_of_lt_succ i.isLt))⟩,
    fun _ _ e => h.1 e⟩

theorem restrict_expand (u : a ⟶ b) : restrict (bounded u) = u := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  have he : clipIndex a i.val = i :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  exact congrArg u.toOrderHom he

theorem expand_restrict (h : Valid m n f) (i : ℕ) (hi : i ≤ m) :
    expand (restrict h) i = f i := congrArg f (min_eq_left hi)

theorem expand_comp (u : a ⟶ b) (v : b ⟶ c) (i : ℕ) :
    expand (u ≫ v) i = expand v (expand u i) := by
  have he : clipIndex b (expand u i) = u.toOrderHom (clipIndex a i) :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ (u.toOrderHom _).isLt))
  exact congrArg (fun j => (v.toOrderHom j).val) he.symm

theorem restrict_equal (hf : Valid m n f) (hg : Valid m n g) (h : ∀ i, i ≤ m → f i = g i) :
    restrict hf = restrict hg := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact Fin.ext (h _ (Nat.le_of_lt_succ i.isLt))

end OrdinalMaps

namespace Shape

open OrdinalMaps

/-- The same simplicial set as a mathlib presheaf on the simplex category. -/
def toSSet (S : Shape) : SSet.{0} where
  obj n := S.obj n.unop.len
  map u := ↾S.pull _ (bounded u.unop)
  map_id n := by
    ext x
    change S.pull _ (bounded (𝟙 n.unop)) x = x
    refine Eq.trans ?_ (S.ident x)
    exact S.congr (fun _ hi => min_eq_left hi) x
  map_comp u v := by
    ext x
    change S.pull _ (bounded (v.unop ≫ u.unop)) x =
      S.pull _ (bounded v.unop) (S.pull _ (bounded u.unop) x)
    rw [S.trans]
    exact S.congr (fun i _ => expand_comp _ _ i) x

def fromSSet (A : SSet.{0}) : Shape where
  obj n := A.obj (Opposite.op ⦋n⦌)
  pull _ h x := A.map (OrdinalMaps.restrict h).op x
  congr h x := by rw [restrict_equal _ _ h]
  ident {n} x := by
    change A.map (𝟙 (Opposite.op ⦋n⦌)) x = _
    rw [A.map_id]
    rfl
  trans hf hg x := by
    rw [← CategoryTheory.comp_apply,← A.map_comp]
    rfl

theorem round_trip (S : Shape) : fromSSet S.toSSet = S := by
  have he : @(fromSSet S.toSSet).pull = @S.pull := by
    funext m n f h x
    exact S.congr (expand_restrict h) x
  cases S
  unfold fromSSet
  congr 1

end Shape

end Parafree.Pro.Homology.Kan

end

/-!
## Simplicial maps and the Orr simplicial set in mathlib
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory CategoryTheory.ConcreteCategory
open OrdinalMaps

namespace Shape

variable {S T U : Shape}

def Map.asNat (f : Map S T) : S.toSSet ⟶ T.toSSet where
  app n := ↾f.atLevel n.unop.len
  naturality _ _ u := by
    ext x
    exact f.natural (bounded u.unop) x

theorem standard_pull (S : Shape) {m n : ℕ} {f : ℕ → ℕ} (h : Valid m n f) (x : S.obj n) :
    S.toSSet.map (OrdinalMaps.restrict h).op x = S.pull f h x :=
  S.congr (expand_restrict h) x

def ofNat (t : S.toSSet ⟶ T.toSSet) : Map S T where
  atLevel n x := t.app (Opposite.op ⦋n⦌) x
  natural h x := by
    erw [← S.standard_pull h,← T.standard_pull h]
    exact ConcreteCategory.congr_hom (t.naturality (OrdinalMaps.restrict h).op) x

def maps (S T : Shape) : Map S T ≃ (S.toSSet ⟶ T.toSSet) where
  toFun := Map.asNat
  invFun := ofNat
  left_inv f := by ext n x; rfl
  right_inv t := by apply SSet.hom_ext; intro n; rfl

theorem nat_comp (f : Map S T) (g : Map T U) :
    (g.comp f).asNat = f.asNat ≫ g.asNat := rfl

theorem back (A : SSet.{0}) : Nonempty ((fromSSet A).toSSet ≅ A) := by
  refine ⟨NatIso.ofComponents (fun i => Iso.refl _) ?_⟩
  intro i j u
  simp only [Iso.refl_hom]
  change A.map (OrdinalMaps.restrict (bounded u.unop)).op = A.map u
  rw [restrict_expand]
  rfl

end Shape

namespace Cells

abbrev orrSet (α : Type) : SSet.{0} := (orr α).toSSet

open Cardinal

/-- All indices on the simplicial set itself use space dimensions.
The arguments of Positive are offset by two. -/
theorem simplicial_result (α : Type) [Finite α] [Nontrivial α] :
    let S := Shape.fromSSet (orrSet α)
    let A := Surface.second ℤ (P α)
    S.Reduced ∧ Subsingleton (S.Homotopy 0) ∧
    Nonempty (A ≃+ S.ReducedH 2) ∧
    (∀ i : ℕ, i ≠ 2 → Subsingleton (S.ReducedH i)) ∧
    Nonempty (A ≃+ S.Positive 0) ∧
    Nonempty (S.Positive 1 ≃+ Whitehead.Gamma A) ∧
    IsAddTorsionFree (S.Positive 1) ∧
    ∀ n : ℕ, Module.rank ℚ (Whitehead.Rationalize (S.Positive n)) = 2 ^ ℵ₀ := by
  dsimp only [orrSet]
  rw [Shape.round_trip]
  obtain ⟨hr,h,he,hv⟩ := moore_space α
  obtain ⟨_,_,hp,ht,hg⟩ := orr_groups α
  exact ⟨hr,h,he,hv,hp,hg,ht,rank_eq α⟩

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## The classifying simplicial set is the categorical nerve of a one-object groupoid
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open _root_.Simplicial CategoryTheory CategoryTheory.ConcreteCategory

namespace Cells

variable {G : Type} [Group G] {n : ℕ}

namespace Comparison

/-- SingleObj uses reversed multiplication for composition. -/
def arrows (x : Tuple G n) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := (x.val j.val)⁻¹ * x.val i.val
  map_id _ := inv_mul_cancel _
  map_comp {i j k} _ _ := by
    change (x.val k.val)⁻¹ * x.val i.val =
      ((x.val k.val)⁻¹ * x.val j.val) * ((x.val j.val)⁻¹ * x.val i.val)
    rw [mul_assoc,mul_inv_cancel_left]

def atZero (x : ComposableArrows (SingleObj G) n) (i : Fin (n+1)) : G :=
  x.map (homOfLE (show 0 ≤ i from Fin.zero_le _))

theorem atZero_zero (x : ComposableArrows (SingleObj G) n) : atZero x 0 = 1 :=
  x.map_id 0

theorem atZero_comp (x : ComposableArrows (SingleObj G) n) {i j : Fin (n+1)} (f : i ⟶ j) :
    atZero x j = (show G from x.map f) * atZero x i :=
  x.map_comp (homOfLE (show 0 ≤ i from Fin.zero_le _)) f

def readTuple (x : ComposableArrows (SingleObj G) n) : Tuple G n :=
  bar n fun i => (atZero x (OrdinalMaps.clipIndex ⦋n⦌ i))⁻¹

theorem readTuple_val (x : ComposableArrows (SingleObj G) n) (i : Fin (n+1)) :
    (readTuple x).val i.val = (atZero x i)⁻¹ := by
  have he : OrdinalMaps.clipIndex ⦋n⦌ i.val = i :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have hz : OrdinalMaps.clipIndex ⦋n⦌ 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le _))
  rw [readTuple,bar_at _ (Nat.le_of_lt_succ i.isLt),he,hz,atZero_zero,inv_one,inv_one,one_mul]

def tuples (G : Type) [Group G] (n : ℕ) :
    Tuple G n ≃ ComposableArrows (SingleObj G) n where
  toFun := arrows
  invFun := readTuple
  left_inv x := by
    apply tuple_eq
    intro i hi
    let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    rw [readTuple_val (arrows x) j]
    change ((x.val i)⁻¹ * x.val 0)⁻¹ = x.val i
    rw [x.property.1,mul_one,inv_inv]
  right_inv x := by
    apply Functor.hext (fun i => Quiver.SingleObj.ext)
    intro i j f
    apply heq_of_eq
    change ((readTuple x).val j.val)⁻¹ * (readTuple x).val i.val = _
    rw [readTuple_val,readTuple_val,inv_inv,atZero_comp x f,mul_inv_cancel_right]

theorem natural {a b : SimplexCategory} (f : a ⟶ b) (x : Tuple G b.len) :
    arrows (bar a.len (x.val ∘ OrdinalMaps.expand f)) =
      (arrows x).whiskerLeft (SimplexCategory.toCat.map f).toFunctor := by
  refine Functor.hext (fun _ => rfl) ?_
  intro i j e
  apply heq_of_eq
  have hi : OrdinalMaps.clipIndex a i.val = i :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have hj : OrdinalMaps.clipIndex a j.val = j :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  change ((bar a.len (x.val ∘ OrdinalMaps.expand f)).val j.val)⁻¹ *
    (bar a.len (x.val ∘ OrdinalMaps.expand f)).val i.val =
    (x.val (f.toOrderHom j).val)⁻¹ * x.val (f.toOrderHom i).val
  rw [bar_at _ (Nat.le_of_lt_succ j.isLt),bar_at _ (Nat.le_of_lt_succ i.isLt)]
  simp only [Function.comp_apply,OrdinalMaps.expand,hi,hj,mul_inv_rev,inv_inv,
    mul_assoc,mul_inv_cancel_left]

end Comparison

def nerveIso (G : Type) [Group G] :
    (Cells.nerve G).toSSet ≅ CategoryTheory.nerve (SingleObj G) :=
  NatIso.ofComponents (fun i => (Comparison.tuples G i.unop.len).toIso) (by
    intro i j f
    ext x
    exact Comparison.natural f.unop x)

end Cells

end Parafree.Pro.Homology.Kan

end

/-!
## Choice-independent Hurewicz transport and the action on integral bar cycles
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open CategoryTheory groupHomology
open Finsupp

namespace Morph

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)]
    [Simplicial X] [Simplicial Y] (f : Morph X Y)

theorem transport_natural (p : Paths X) (r : Paths Y) {x : Ab (X 1)} (hx : bd X 0 x = 0) :
    f.atGroup 0 (p.toClass x) = r.toClass (abMap (f.map 1) x) := by
  obtain ⟨x,rfl⟩ := ab_surjective x
  have hw : r.toClass (ab (f.map 1 (p.ends x))) = 0 := by
    rw [ab_eq (p.ends_ab hx) (f.map 1),f.degen (show 0 ≤ 0 by decide),
      r.toClass_ab,r.transport_s]
    rfl
  change f.atGroup 0 (p.toClass (ab x)) = _
  rw [p.toClass_ab,abMap_apply]
  change Additive.ofMul (cls (f.sphere (p.closing x))) = _
  rw [← r.transport_cycle,← r.toClass_ab]
  change r.toClass (ab (f.map 1 (x * (p.ends x)⁻¹))) = _
  rw [map_mul,map_inv,ab_mul,ab_inv,map_add,map_neg,hw,neg_zero,add_zero]

end Morph

namespace CycleMap

variable {G H : Type} [Group G] [Group H] (t : G →* H) {n : ℕ}

abbrev push (n : ℕ) : C G n →+ C H n :=
  ((Orr.barMap t).f n).hom.toAddMonoidHom

theorem labels_map (v : ℕ → G) : labels n (t ∘ v) = t ∘ labels n v := by
  funext i
  simp only [Function.comp_apply,labels]
  cases i.val <;> simp [increment]

theorem push_block (v : ℕ → G) :
    push t n (block n v) = block n (t ∘ v) := by
  change (chainsMap (B := T H) t (𝟙 (T G))).f n (single (labels n v) 1) =
    single (labels n (t ∘ v)) 1
  erw [chainsMap_f_single,labels_map t]
  rfl

abbrev onCycles : cycles₂ (T G) →+ cycles₂ (T H) :=
  (mapCycles₂ (B := T H) t (𝟙 (T G))).hom.toAddMonoidHom

abbrev onH : Surface.second ℤ G →+ Surface.second ℤ H := (Orr.inducedH t 2).hom.toAddMonoidHom

theorem onH_pi (z : cycles₂ (T G)) :
    onH t (Coeff.pi₂ _ z) = Coeff.pi₂ _ (onCycles t z) :=
  H2π_comp_map_apply (B := T H) t (𝟙 (T G)) z

theorem rep_map (z : cycles₂ (T G)) : rep (onCycles t z) = push t 2 (rep z) := by
  have h : chainsMap₂ (B := T H) t (𝟙 (T G)) ≫ (chainsIso₂ (T H)).inv =
      (chainsIso₂ (T G)).inv ≫ (Orr.barMap t).f 2 := by
    rw [Iso.eq_inv_comp,← Category.assoc,← chainsMap_f_2_comp_chainsIso₂,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rfl
  exact ConcreteCategory.congr_hom h z.val

variable {α β : Type} {μ : α → G} {ν : β → H}

def Over (f : Morph (Loop μ) (Loop ν)) : Prop :=
  ∀ n (v : ℕ → G), f.map n (path μ n v) = path ν n (t ∘ v)

variable {t} {f : Morph (Loop μ) (Loop ν)}

theorem into_push (h : Over t f) (x : C G (n+1)) :
    into ν n (push t (n+1) x) = abMap (f.map n) (into μ n x) := by
  induction x using blocks
  · simp
  · rename_i a b ha hb
    simp only [map_add,ha,hb]
  · rename_i r v
    simp only [map_zsmul,push_block,into_block,abMap_apply,h n v]

theorem natural (h : Over t f) (p : Paths (Loop μ)) (r : Paths (Loop ν)) (z : cycles₂ (T G)) :
    f.atGroup 0 (fromBar p (rep z)) = fromBar r (rep (onCycles t z)) := by
  have hx := into_diff μ (n := 0) (rep z)
  rw [rep_diff z,map_zero,eq_neg_iff_add_eq_zero,zero_add] at hx
  rw [fromBar,fromBar,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,rep_map,
    into_push h,f.transport_natural p r hx]

end CycleMap

end Parafree.Pro.Homology.Kan

end

/-!
## Natural integral isomorphisms in degrees two and three for the Orr cone
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open Whitehead groupHomology
open scoped TensorProduct

namespace CycleMap

variable {α β : Type} [Finite α] [Finite β]

omit [Finite α] in
/-- Every homomorphism of the two target groups extends to a map of
loop groups of cones. The choice of filling is immaterial in degrees 2 and 3. -/
theorem lift_exists (t : P α →* P β) : ∃ f : Morph (space α) (space β), Over t f := by
  obtain ⟨p⟩ := paths_of_connected (orr_connected β)
  let a := unit (FreeGroup α) ∘ FreeGroup.of
  let b := unit (FreeGroup β) ∘ FreeGroup.of
  let u : Marked.Hom (BarSpace.none (P α)) b := ⟨t,Empty.elim,fun x => Empty.elim x⟩
  let v : Cofiber.Data a (space β) := {
    base := u.morph
    edge := p.up.comp ((u.morph.map 0).comp ((Cofiber.meridian a).map 0))
    left := fun x => p.left _
    right := fun x => p.right _ }
  exact ⟨v.glue,fun n w => (v.extend_path w).trans (u.map_path w)⟩

abbrev A (α : Type) := Surface.second ℤ (P α)

def routes (α : Type) [Finite α] : Paths (space α) :=
  (paths_of_connected (orr_connected α)).some

theorem based (α : Type) [Finite α] :
    ∃ e : A α ≃+ higher α 0, ∀ z : cycles₂ (Kan.T (P α)),
      e (Coeff.pi₂ _ z) = fromBar (routes α) (rep z) :=
  comparison_lift (routes α) (extend_disks (j := unit (FreeGroup α)) (MonoidHom.id _) fun _ => rfl)

def two (α : Type) [Finite α] : A α ≃+ higher α 0 := (based α).choose

theorem two_rep (z : cycles₂ (Kan.T (P α))) :
    two α (Coeff.pi₂ _ z) = fromBar (routes α) (rep z) :=
  (based α).choose_spec z

def three (α : Type) [Finite α] : higher α 1 ≃ₗ[ℤ] Gamma (A α) :=
  (whiteheadIso α).symm.trans (QuadraticMap.iso (two α).symm)

variable {t : P α →* P β} {f : Morph (space α) (space β)} (h : Over t f)

include h in
theorem two_natural (x : A α) : f.atGroup 0 (two α x) = two β (onH t x) := by
  obtain ⟨z,rfl⟩ := Coeff.pi₂_surj (Kan.T (P α)) x
  rw [two_rep,onH_pi,two_rep,natural h]

include h in
theorem two_symm_natural (x : higher α 0) :
    (two β).symm (f.atGroup 0 x) = onH t ((two α).symm x) := by
  apply (two β).injective
  rw [AddEquiv.apply_symm_apply,← two_natural h,AddEquiv.apply_symm_apply]

include h in
theorem three_natural (x : higher α 1) :
    three β (f.atGroup 1 x) = QuadraticMap.send (onH t) (three α x) := by
  have he : (two β).symm.toAddMonoidHom.comp (f.atGroup 0) =
      (onH t).comp (two α).symm.toAddMonoidHom := AddMonoidHom.ext (two_symm_natural h)
  rw [three,three,LinearEquiv.trans_apply,LinearEquiv.trans_apply,Morph.natural_iso]
  exact DFunLike.congr_fun
    ((QuadraticMap.comp (f.atGroup 0) (two β).symm.toAddMonoidHom).trans
      ((congrArg QuadraticMap.send he).trans
        (QuadraticMap.comp (two α).symm.toAddMonoidHom (onH t)).symm)) _

def tensorMap {D E : Type} [AddCommGroup D] [AddCommGroup E] (f : D →+ E) :
    Whitehead.T D →ₗ[ℤ] Whitehead.T E := TensorProduct.map (Coeff.overZ f) (Coeff.overZ f)

include h in
theorem square_natural (x : higher α 1) :
    Whitehead.canonical _ (three β (f.atGroup 1 x)) =
      tensorMap (onH t)
        (Whitehead.canonical _ (three α x)) := by
  rw [three_natural h]
  exact DFunLike.congr_fun (QuadraticMap.tensor_natural (onH t)) _

theorem independent (t : P α →* P β) (f g : Morph (space α) (space β))
    (hf : Over t f) (hg : Over t g) :
    f.atGroup 0 = g.atGroup 0 ∧ f.atGroup 1 = g.atGroup 1 := by
  constructor
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨u,rfl⟩ := (two α).surjective x
    rw [two_natural hf,two_natural hg]
  · apply AddMonoidHom.ext
    intro x
    apply (three β).injective
    rw [three_natural hf,three_natural hg]

end CycleMap

end Parafree.Pro.Homology.Kan

end

/-!
## Naturality of the degree-three formula on maps of the reduced mapping cones
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Cells

open CycleMap Whitehead

variable {α β : Type} [Finite α] [Finite β] (t : P α →* P β)
  (f : Shape.Map (orr α) (orr β))

/-- The restriction to the bar construction is prescribed. -/
def ExtendsBar (t : P α →* P β) (f : Shape.Map (orr α) (orr β)) : Prop :=
  ∀ n v, f.atLevel n (simplex (canonical α) n v) = simplex (canonical β) n (t ∘ v)

def conjugate (f : Shape.Map (orr α) (orr β)) : Morph (space α) (space β) :=
  ((compare (canonical β)).comp f.loops).comp (reverse (canonical α))

omit [Finite α] [Finite β] in
theorem conjugate_over (h : ExtendsBar t f) : Over t (conjugate f) := by
  intro n v
  change (compare (canonical β)).map n
    (f.loops.map n (encode (canonical α) n (path (canonical α) n v))) = _
  rw [encode_path,Shape.Map.loops_letter,h,compare_letter,letter_simplex]
  apply path_eq
  intro i _
  simp [root,bead]

def isoTwo (α : Type) [Finite α] : (orr α).Positive 0 ≃+ A α :=
  (positiveEquiv (canonical α) 0).trans (two α).symm

def isoThree (α : Type) [Finite α] : (orr α).Positive 1 ≃+ Gamma (A α) :=
  (positiveEquiv (canonical α) 1).trans (three α).toAddEquiv

omit [Finite α] [Finite β] in
theorem conjugate_apply {n : ℕ} (x : (orr α).Positive n) :
    (conjugate f).atGroup n (positiveEquiv (canonical α) n x) =
      positiveEquiv (canonical β) n (f.induced n x) := by
  let e := positiveEquiv (canonical α) n
  rw [conjugate,Morph.at_comp,Morph.at_comp]
  change (compare (canonical β)).atGroup n
    (f.loops.atGroup n (e.symm (e x))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem isoTwo_natural (h : ExtendsBar t f) (x : (orr α).Positive 0) :
    isoTwo β (f.induced 0 x) = onH t (isoTwo α x) := by
  rw [isoTwo,isoTwo,AddEquiv.trans_apply,AddEquiv.trans_apply,← conjugate_apply,
    two_symm_natural (conjugate_over t f h)]

theorem isoThree_natural (h : ExtendsBar t f) (x : (orr α).Positive 1) :
    isoThree β (f.induced 1 x) = QuadraticMap.send (onH t) (isoThree α x) := by
  rw [isoThree,isoThree,AddEquiv.trans_apply,AddEquiv.trans_apply,← conjugate_apply]
  exact three_natural (conjugate_over t f h) _

theorem fixed_natural (h : ExtendsBar t f) (x : (orr α).Positive 1) :
    Whitehead.canonical _ (isoThree β (f.induced 1 x)) =
      tensorMap (onH t)
        (Whitehead.canonical _ (isoThree α x)) := by
  rw [isoThree_natural t f h]
  exact DFunLike.congr_fun (QuadraticMap.tensor_natural (onH t)) _

end Cells

end Parafree.Pro.Homology.Kan

end
