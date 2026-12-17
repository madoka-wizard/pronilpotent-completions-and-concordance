module

public import Parafree.HmlFibreProduct
public import Parafree.HmlIcoCover
public import Parafree.HmlTheoremB
public import Parafree.HmlTheoremD
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The two epimorphisms and finite presentations in the counterexample
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Ico

def leftPair (i : Bool) : A := if i then b3 else a3
def rightPair (i : Bool) : A := if i then b5 else a5

theorem left_power (i) : leftPair i ^ 3 = 1 := by cases i; exact a3_pow; exact b3_pow
theorem right_power (i) : rightPair i ^ 5 = 1 := by cases i; exact a5_pow; exact b5_pow

def α3 : X 3 →* A := pair leftPair left_power
def α5 : X 5 →* A := pair rightPair right_power

theorem left_faithful : Faithful α3 := by
  apply pair_faithful (by decide)
  intro i
  cases i
  · exact a3_ne
  exact b3_ne

theorem right_faithful : Faithful α5 := by
  apply pair_faithful (by decide)
  intro i
  cases i
  · exact a5_ne
  exact b5_ne

theorem left_onto : Function.Surjective α3 := by
  apply MonoidHom.range_eq_top.mp
  apply top3
  · exact ⟨basis 3 false,pair_basis _ _ _⟩
  exact ⟨basis 3 true,pair_basis _ _ _⟩

theorem right_onto : Function.Surjective α5 := by
  apply MonoidHom.range_eq_top.mp
  apply top5
  · exact ⟨basis 5 false,pair_basis _ _ _⟩
  exact ⟨basis 5 true,pair_basis _ _ _⟩

abbrev H := X 3 × X 5
abbrev G : Subgroup H := pull α3 α5

theorem actual_index : G.index = 120 := (index left_onto _).trans order

instance open_subgroup : G.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (actual_index ▸ by decide)

namespace Direct

open scoped commutatorElement

variable {α β B C Q : Type} [Group B] [Group C] [Group Q]

theorem commutes (f : FreeGroup α →* Q) (t : Q)
    (h : ∀ i, Commute t (f (FreeGroup.of i))) (w : FreeGroup α) :
    Commute t (f w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one];exact Commute.one_right _
  | of i => exact h i
  | inv_of i ih => rw [map_inv];exact ih.inv_right
  | mul a b ha hb => rw [map_mul];exact ha.mul_right hb

def a (α β : Type) : FreeGroup α →* FreeGroup (α ⊕ β) :=
  FreeGroup.lift fun i => FreeGroup.of (Sum.inl i)

def b (α β : Type) : FreeGroup β →* FreeGroup (α ⊕ β) :=
  FreeGroup.lift fun i => FreeGroup.of (Sum.inr i)

def link (i : α × β) : FreeGroup (α ⊕ β) :=
  ⁅FreeGroup.of (Sum.inl i.1 : α ⊕ β),FreeGroup.of (Sum.inr i.2 : α ⊕ β)⁆

theorem normal (p : FreeGroup (α ⊕ β) →* Q) (h : ∀ i, p (link i) = 1)
    (w : FreeGroup (α ⊕ β)) : ∃ x y, p w = p (a α β x) * p (b α β y) := by
  have hc (x y) : Commute (p (a α β x)) (p (b α β y)) := by
    refine commutes (p.comp (b α β)) _ (fun j => (commutes (p.comp (a α β)) _ ?_ x).symm) y
    intro i
    apply Commute.symm
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,a,b,
      FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,← commutatorElement_eq_one_iff_commute,
      ← map_commutatorElement]
    exact h (i,j)
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1,1,by simp⟩
  | of u =>
    cases u with
    | inl i => exact ⟨FreeGroup.of i,1,by simp [a]⟩
    | inr i => exact ⟨1,FreeGroup.of i,by simp [b]⟩
  | inv_of u ih =>
    obtain ⟨x,y,hxy⟩ := ih
    exact ⟨x⁻¹,y⁻¹,by rw [map_inv,hxy,(hc x y).eq,mul_inv_rev,map_inv,map_inv,map_inv,map_inv]⟩
  | mul u v hu hv =>
    obtain ⟨x,y,hxy⟩ := hu
    obtain ⟨z,t,hzt⟩ := hv
    refine ⟨x*z,y*t,?_⟩
    rw [map_mul,hxy,hzt,map_mul (a α β),map_mul (b α β),map_mul p (a α β x),
      map_mul p (b α β y),mul_assoc,← mul_assoc (p (b α β y)),(hc z y).symm.eq,mul_assoc,mul_assoc]

theorem finitely_presented (B C : Type) [Group B] [Group C]
    [hb : Group.IsFinitelyPresented B] [hc : Group.IsFinitelyPresented C] :
    Group.IsFinitelyPresented (B × C) := by
  classical
  obtain ⟨m,f,hf,S,hS,hs⟩ := hb.out
  obtain ⟨n,g,hg,T,hT,ht⟩ := hc.out
  let A := Fin m
  let D := Fin n
  let π := FreeGroup.lift (Sum.elim (fun i : A => (f (FreeGroup.of i),(1 : C)))
    (fun j : D => ((1 : B),g (FreeGroup.of j))))
  have hl (x) : π (a A D x) = (f x,1) := by
    have e : π.comp (a A D) = (MonoidHom.inl B C).comp f := by
      apply FreeGroup.ext_hom;intro i;simp [a,π]
    exact DFunLike.congr_fun e x
  have hr (y) : π (b A D y) = (1,g y) := by
    have e : π.comp (b A D) = (MonoidHom.inr B C).comp g := by
      apply FreeGroup.ext_hom;intro i;simp [b,π]
    exact DFunLike.congr_fun e y
  have surj : Function.Surjective π := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := hf u
    obtain ⟨y,rfl⟩ := hg v
    exact ⟨a A D x * b A D y,by rw [map_mul,hl,hr];simp⟩
  let R := (a A D '' S ∪ b A D '' T) ∪ Set.range (link (α := A) (β := D))
  have valid : R ⊆ π.ker := by
    rintro _ ((⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)|⟨i,rfl⟩) <;> apply MonoidHom.mem_ker.mpr
    · have he : x ∈ f.ker := hs ▸ Subgroup.subset_normalClosure hx
      rw [hl,MonoidHom.mem_ker.mp he];rfl
    · have he : y ∈ g.ker := ht ▸ Subgroup.subset_normalClosure hy
      rw [hr,MonoidHom.mem_ker.mp he];rfl
    rw [link,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    simp [π]
  apply Group.IsFinitelyPresented.of_surjective π surj
  refine ⟨R,((hS.image _).union (hT.image _)).union (Set.finite_range _),
    le_antisymm (Subgroup.normalClosure_le_normal valid) ?_⟩
  let N := Subgroup.normalClosure R
  let q := QuotientGroup.mk' N
  have zero {w} (hw : w ∈ R) : q w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hw)
  have hk : f.ker ≤ (q.comp (a A D)).ker := by
    rw [← hs]
    exact Subgroup.normalClosure_le_normal fun x hx => zero (.inl (.inl ⟨x,hx,rfl⟩))
  have hk' : g.ker ≤ (q.comp (b A D)).ker := by
    rw [← ht]
    exact Subgroup.normalClosure_le_normal fun y hy => zero (.inl (.inr ⟨y,hy,rfl⟩))
  let p := QuotientGroup.lift N π (Subgroup.normalClosure_le_normal valid)
  intro w hw
  obtain ⟨x,y,he⟩ := normal q (fun i => zero (.inr ⟨i,rfl⟩)) w
  have hxy : p (q (a A D x) * q (b A D y)) = 1 := by rw [← he];exact hw
  rw [map_mul] at hxy
  change π (a A D x) * π (b A D y) = 1 at hxy
  rw [hl,hr] at hxy
  have hx : f x = 1 := by simpa using congrArg Prod.fst hxy
  have hy : g y = 1 := by simpa using congrArg Prod.snd hxy
  have hz : q (a A D x) = 1 := hk hx
  have hz' : q (b A D y) = 1 := hk' hy
  exact (QuotientGroup.eq_one_iff _).mp (show q w = 1 by rw [he,hz,hz',one_mul])

end Direct

theorem H_fp : Group.IsFinitelyPresented H := by
  let _ := fp 3
  let _ := fp 5
  exact Direct.finitely_presented _ _

theorem G_fp : Group.IsFinitelyPresented G := by
  have _ := left_faithful.free
  have _ := right_faithful.free
  have _ := finite_presentation (G := α3.ker)
  have _ := finite_presentation (G := α5.ker)
  have _ := Direct.finitely_presented α3.ker α5.ker
  exact Coherence.finite_extension _ (Group.IsFinitelyPresented.equiv (axes α3 α5))

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Residual nilpotence and torsion in the two groups of Remark 7.2
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Ico Classifying

variable {B D : Type} [Group B] [Group D] {q : ℕ}

theorem residual_image (f : B →* D) {x : B} (hx : x ∈ residual B) :
    f x ∈ residual D := by
  apply Subgroup.mem_iInf.mpr
  intro i
  apply quot_eq_one.mp
  exact lowerCentral_le_ker ((quot _ i).comp f) (nil_stage _ _)
    (Subgroup.mem_iInf.mp hx i)

theorem separated [NeZero q] (hp : q.Prime) : residual (X q) = ⊥ := by
  apply bot_unique
  intro x hx
  by_contra hn
  obtain ⟨Q,_,_,hp',v,hv⟩ := residual_p hp x hn
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨n,h⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hp'.isNilpotent
  exact hv (lowerCentral_le_ker v h (Subgroup.mem_iInf.mp hx n))

theorem H_residual : residual H = ⊥ := by
  apply bot_unique
  intro x hx
  have ha := residual_image (MonoidHom.fst _ _) hx
  have hb := residual_image (MonoidHom.snd _ _) hx
  rw [separated (by decide : Nat.Prime 3),Subgroup.mem_bot] at ha
  rw [separated (by decide : Nat.Prime 5),Subgroup.mem_bot] at hb
  exact Prod.ext ha hb

theorem G_residual : residual G = ⊥ := by
  apply bot_unique
  intro x hx
  have h := residual_image G.subtype hx
  rw [H_residual,Subgroup.mem_bot] at h
  exact Subtype.ext h

theorem tf_free (D : Type) [Group D] [IsFreeGroup D] : NoTorsion D := by
  let e := IsFreeGroup.toFreeGroup D
  exact Pro.no_torsion (e := (Pro.unit _).comp e.toMonoidHom)
    ((free_injective _).comp e.injective)

theorem torsion_order [NeZero q] {x : X q} {m : ℕ} (hm : 0 < m) (hx : x^m = 1) :
    x^q = 1 := by
  have hk : x^q ∈ (fold q).ker := by
    rw [MonoidHom.mem_ker,map_pow]
    have hc : Nat.card (Cp q) = q :=
      (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod q)
    have h := pow_card_eq_one' (x := fold q x)
    rwa [hc] at h
  let _ := fold_free (q := q)
  have he : (⟨x^q,hk⟩ : (fold q).ker)^m = 1 := by
    apply Subtype.ext
    change (x^q)^m = 1
    rw [← pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]
  exact congrArg Subtype.val (tf_free _ _ m hm he)

theorem coprime (z : D) (h : z^3 = 1) (k : z^5 = 1) : z = 1 := by
  calc
    z = z^5 * z := by rw [k,one_mul]
    _ = (z^3)^2 := by group
    _ = 1 := by rw [h,one_pow]

theorem G_tf : NoTorsion G := by
  intro g n hn hg
  have hx : g.val.1^n = 1 := map_pow ((MonoidHom.fst _ _).comp G.subtype) g n |>.symm.trans
    ((congrArg ((MonoidHom.fst _ _).comp G.subtype) hg).trans (map_one _))
  have hy : g.val.2^n = 1 := map_pow ((MonoidHom.snd _ _).comp G.subtype) g n |>.symm.trans
    ((congrArg ((MonoidHom.snd _ _).comp G.subtype) hg).trans (map_one _))
  have he : α3 g.val.1 = α5 g.val.2 := g.property
  have hu : α3 g.val.1 = 1 := coprime _
    (by rw [← map_pow,torsion_order hn hx,map_one])
    (by rw [he,← map_pow,torsion_order hn hy,map_one])
  let _ := left_faithful.free
  let _ := right_faithful.free
  have ha := tf_free α3.ker ⟨g.val.1,hu⟩ n hn (Subtype.ext hx)
  have hb := tf_free α5.ker ⟨g.val.2,he.symm.trans hu⟩ n hn (Subtype.ext hy)
  exact Subtype.ext (Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb))

end Parafree.Pro.Homology.Revised.Fibre

end
