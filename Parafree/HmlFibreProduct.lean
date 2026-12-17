module

public import Parafree.HmlFibreMagnus
public import Parafree.HmlStarRigid
public import Parafree.FiniteExtensionFP
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Free products of two cyclic groups and their open free subgroups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Monoid.CoprodI MulAction Adic.Star

variable {q : ℕ} [NeZero q] {B K : Type} [Group B] [Group K]

abbrev family (q : ℕ) (_ : Bool) := Cp q
abbrev X (q : ℕ) := Monoid.CoprodI (family q)

def factor (q : ℕ) (i : Bool) : Cp q →* X q :=
  Monoid.CoprodI.of (M := family q) (i := i)

instance fg (q : ℕ) [NeZero q] : Group.FG (X q) := by
  let f : Bool × Cp q → X q := fun p => factor q p.1 p.2
  refine Group.fg_iff.mpr ⟨Set.range f,top_unique ?_,Set.finite_range f⟩
  intro x _
  refine Monoid.CoprodI.induction_on x (Subgroup.one_mem _) ?_ ?_
  · exact fun i a => Subgroup.subset_closure ⟨(i,a),rfl⟩
  exact fun _ _ => Subgroup.mul_mem _

def Faithful (p : X q →* B) := ∀ i, Function.Injective (p.comp (factor q i))

omit [NeZero q] in
theorem Faithful.fixed {p : X q →* B} (hp : Faithful p) (v : Vertex (family q)) (g : X q)
    (he : act g v = v) (hg : p g = 1) : g = 1 := by
  cases v with
  | core w => exact fixed_core he
  | leaf i w hw =>
    rw [leaf_mark] at he
    obtain ⟨a,ha⟩ := fixed_mark he
    have hh := congrArg p ha
    rw [map_mul,map_mul,map_inv,hg,mul_one,inv_mul_cancel] at hh
    have h : a = 1 := hp i (hh.symm.trans (map_one _).symm)
    rw [h,map_one,mul_assoc,inv_mul_eq_one,eq_comm,mul_eq_right] at ha
    exact ha

theorem trivial_free (K : Type) [Group K] [Subsingleton K] : IsFreeGroup K :=
  IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective (1 : FreeGroup (Fin 0) →* K)
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩)

omit [NeZero q] in
theorem Faithful.free {p : X q →* B} (hp : Faithful p) : IsFreeGroup p.ker := by
  let _ := MulAction.compHom (Vertex (family q)) p.ker.subtype
  obtain ⟨actE, hc, he⟩ := edges p.ker.subtype p.ker.subtype_injective
  apply RootedTree.isFreeGroup _ hc _ he
  intro v
  have ht (z : stabilizer p.ker v) : z = 1 :=
    Subtype.ext (Subtype.ext (hp.fixed v z.val.val (mem_stabilizer_iff.mp z.property)
      z.val.property))
  let _ : Subsingleton (stabilizer p.ker v) := ⟨fun x y => (ht x).trans (ht y).symm⟩
  exact trivial_free _

def fold (q : ℕ) : X q →* Cp q :=
  Monoid.CoprodI.lift (M := family q) fun _ => MonoidHom.id _

omit [NeZero q] in
theorem fold_factor (i : Bool) (a : Cp q) : fold q (factor q i a) = a :=
  Monoid.CoprodI.lift_of (M := family q) (N := Cp q) (fun _ => MonoidHom.id (Cp q)) (i := i) a

omit [NeZero q] in
theorem fold_free : IsFreeGroup (fold q).ker := by
  apply Faithful.free
  intro i x y h
  exact (fold_factor i x).symm.trans (h.trans (fold_factor i y))

omit [NeZero q] in
theorem index_fold : (fold q).ker.index = q := by
  have he : Function.Surjective (fold q) :=
    fun a => ⟨factor q false a,fold_factor _ _⟩
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr he,Nat.card_congr
    (Subgroup.topEquiv (G := Cp q)).toEquiv]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod q)

theorem residual_p (hp : q.Prime) : ResiduallyP (X q) q := by
  let _ := fold_free (q := q)
  exact free_kernel hp (fold q).ker (k := 1) (index_fold.trans (pow_one _).symm)

theorem fp (q : ℕ) [NeZero q] : Group.IsFinitelyPresented (X q) := by
  let _ := fold_free (q := q)
  let _ := Subgroup.fg_of_index_ne_zero (fold q).ker
  exact Coherence.finite_extension _ (finite_presentation (G := (fold q).ker))

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## The two-factor universal property with prescribed images of generators
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Monoid.CoprodI MulAction Adic.Star

variable {q : ℕ} [NeZero q] {B K : Type} [Group B] [Group K]

def gen (q : ℕ) : Cp q := Multiplicative.ofAdd 1

theorem gen_pow (a : Cp q) : gen q ^ a.toAdd.val = a := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul]
  change ((a.toAdd.val : ℕ) : ZMod q) * 1 = a.toAdd
  rw [mul_one,ZMod.natCast_zmod_val]

theorem period (q : ℕ) : gen q ^ q = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul]
  change ((q : ℕ) : ZMod q) * 1 = 0
  rw [ZMod.natCast_self,zero_mul]

def cyclic (u : B) (h : u^q = 1) : Cp q →* B where
  toFun a := u^a.toAdd.val
  map_one' := by change u^(0 : ZMod q).val = 1; rw [ZMod.val_zero,pow_zero]
  map_mul' a b := by
    change u^(a.toAdd + b.toAdd).val = _
    have he : a.toAdd + b.toAdd = ((a.toAdd.val + b.toAdd.val : ℕ) : ZMod q) := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [he,ZMod.val_natCast,← pow_add]
    conv_lhs => rw [← pow_mod_orderOf]
    rw [Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one h),pow_mod_orderOf]

theorem cyclic_injective {u : B} (hp : q.Prime) (h : u^q = 1) (hu : u ≠ 1) :
    Function.Injective (cyclic u h) := by
  let _ : Fact q.Prime := ⟨hp⟩
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have he : orderOf u ∣ a.toAdd.val := orderOf_dvd_of_pow_eq_one ha
  rw [orderOf_eq_prime h hu] at he
  apply Multiplicative.toAdd.injective
  exact (ZMod.natCast_zmod_val a.toAdd).symm.trans (ZMod.natCast_eq_zero_iff _ _ |>.mpr he)

def basis (q : ℕ) (i : Bool) := factor q i (gen q)

theorem basis_pow (q : ℕ) (i : Bool) : basis q i ^ q = 1 := by
  rw [basis,← map_pow,period,map_one]

theorem ext {f g : X q →* B} (h : ∀ i, f (basis q i) = g (basis q i)) : f = g := by
  refine Monoid.CoprodI.ext_hom _ _ (fun i => ?_)
  apply MonoidHom.ext
  intro a
  change f (factor q i a) = g (factor q i a)
  rw [← gen_pow a,map_pow,map_pow,map_pow]
  exact congrArg (· ^ a.toAdd.val) (h i)

def pair (u : Bool → B) (h : ∀ i, u i ^ q = 1) : X q →* B :=
  Monoid.CoprodI.lift (M := family q) (fun i => cyclic (u i) (h i))

theorem pair_basis (u : Bool → B) (h : ∀ i, u i ^ q = 1) (i : Bool) :
    pair u h (basis q i) = u i := by
  rw [pair,basis,factor,Monoid.CoprodI.lift_of]
  change u i ^ (1 : ZMod q).val = u i
  rw [ZMod.val_one_eq_one_mod]
  conv_lhs => rw [← pow_mod_orderOf]
  rw [Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one (h i)),pow_mod_orderOf,pow_one]

theorem pair_faithful (hp : q.Prime) (u : Bool → B) (h : ∀ i, u i ^ q = 1)
    (hn : ∀ i, u i ≠ 1) : Faithful (pair u h) := by
  intro i
  rw [pair,factor,Monoid.CoprodI.lift_comp_of]
  exact cyclic_injective hp _ (hn _)

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Cosets of the fibre product and its common kernel
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {B C D V : Type} [Group B] [Group C] [Group D] [Group V]
  {p : B →* D} {t : C →* D}

def pull (p : B →* D) (t : C →* D) : Subgroup (B × C) where
  carrier := {g | p g.1 = t g.2}
  one_mem' := (map_one _).trans (map_one _).symm
  mul_mem' {x y} hx hy := (map_mul p x.1 y.1).trans
    ((congrArg₂ (· * ·) hx hy).trans (map_mul t _ _).symm)
  inv_mem' {x} hx := (map_inv p x.1).trans ((congrArg Inv.inv hx).trans (map_inv t _).symm)

theorem mem_pull (w : B × C) : w ∈ pull p t ↔ p w.1 = t w.2 := Iff.rfl

def delta (p : B →* D) (t : C →* D) (g : B × C) := p g.1 * (t g.2)⁻¹

theorem delta_eq (g h : B × C) : delta p t g = delta p t h ↔ g⁻¹ * h ∈ pull p t := by
  change p g.1 * (t g.2)⁻¹ = p h.1 * (t h.2)⁻¹ ↔
    p (g.1⁻¹ * h.1) = t (g.2⁻¹ * h.2)
  rw [map_mul,map_mul,map_inv,map_inv]
  constructor
  · intro e
    have hc : p g.1 * (t g.2)⁻¹ * t h.2 = p h.1 :=
      (congrArg (· * t h.2) e).trans (inv_mul_cancel_right _ _)
    rw [← hc,mul_assoc (p g.1),inv_mul_cancel_left]
  intro e
  have hc : p h.1 = p g.1 * ((t g.2)⁻¹ * t h.2) :=
    (inv_mul_eq_iff_eq_mul.mp e)
  rw [hc,← mul_assoc,mul_inv_cancel_right]

def quotient (hp : Function.Surjective p) (t : C →* D) :
    ((B × C) ⧸ pull p t) ≃ D := by
  let f : ((B × C) ⧸ pull p t) → D := Quotient.lift (delta p t)
    (fun g h he => (delta_eq g h).mpr (QuotientGroup.leftRel_apply.mp he))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro g h
    induction g using QuotientGroup.induction_on with
    | H g =>
      induction h using QuotientGroup.induction_on with
      | H h => exact fun hh => QuotientGroup.eq.mpr ((delta_eq g h).mp hh)
  intro x
  obtain ⟨b,rfl⟩ := hp x
  exact ⟨QuotientGroup.mk (b,(1:C)),by change p b * (t 1)⁻¹ = _; simp⟩

theorem index (hp : Function.Surjective p) (t : C →* D) :
    (pull p t).index = Nat.card D :=
  (pull p t).index_eq_card.trans (Nat.card_congr (quotient hp t))

def common (p : B →* D) (t : C →* D) : pull p t →* D :=
  p.comp ((MonoidHom.fst B C).comp (pull p t).subtype)

theorem common_surj (hp : Function.Surjective p) (ht : Function.Surjective t) :
    Function.Surjective (common p t) := by
  intro d
  obtain ⟨b,rfl⟩ := hp d
  obtain ⟨c,hc⟩ := ht (p b)
  exact ⟨⟨(b,c),hc.symm⟩,rfl⟩

def axes (p : B →* D) (t : C →* D) : (p.ker × t.ker) ≃* (common p t).ker where
  toFun x := ⟨⟨(x.1,x.2),(MonoidHom.mem_ker.mp x.1.property).trans
    (MonoidHom.mem_ker.mp x.2.property).symm⟩,x.1.property⟩
  invFun x := (⟨x.val.val.1,x.property⟩,⟨x.val.val.2,
    ((mem_pull _).mp x.val.property).symm.trans x.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Parafree.Pro.Homology.Revised.Fibre

end
