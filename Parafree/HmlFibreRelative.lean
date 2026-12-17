module

public import Parafree.HmlFibreResidual
public import Parafree.HmlIcoCover
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A perfect quotient contributes nothing to a nilpotent image
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Ico

variable {B D V : Type} [Group B] [Group D] [Group V] {p : B →* D}

theorem descend (hp : Function.Surjective p) (f : B →* V) (h : p.ker ≤ f.ker) :
    ∃ w : D →* V, ∀ b, w (p b) = f b :=
  ⟨p.liftOfSurjective hp ⟨f,h⟩,fun _ => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩

theorem perfect_A : commutator A = ⊤ := by
  rw [← Abelianization.ker_of,Ico.perfect (Abelianization.of : A →* Abelianization A)]
  exact top_unique fun _ _ => rfl

theorem kills_A [Group.IsNilpotent V] (f : A →* V) (a : A) : f a = 1 := by
  have he (n : ℕ) : ∀ a : A, f a ∈ lowerCentral V n := by
    induction n with
    | zero => exact fun _ => Subgroup.mem_top _
    | succ i ih =>
      have h : commutator A ≤ (lowerCentral V (i+1)).comap f := by
        apply Subgroup.commutator_le.mpr
        intro x _ y _
        rw [Subgroup.mem_comap,map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (ih _) (Subgroup.mem_top _)
      exact fun x => h (perfect_A.ge (Subgroup.mem_top x))
  obtain ⟨i,hi⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent V)
  exact Subgroup.mem_bot.mp (hi.le (he i a))

theorem captures [Group.IsNilpotent V] {j : B →* A} (hj : Function.Surjective j)
    (f : B →* V) (b : B) : ∃ n : j.ker, f n = f b := by
  let g := f.rangeRestrict
  let L := j.ker.map g
  let _ : L.Normal := Subgroup.Normal.map inferInstance g f.rangeRestrict_surjective
  let q := QuotientGroup.mk' L
  have hc : j.ker ≤ (q.comp g).ker := fun x hx =>
    (QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩
  obtain ⟨u,hu⟩ := descend hj (q.comp g) hc
  have he : g b ∈ L := (QuotientGroup.eq_one_iff _).mp ((hu b).symm.trans (kills_A u _))
  obtain ⟨n,hn,he⟩ := he
  exact ⟨⟨n,hn⟩,congrArg Subtype.val he⟩

theorem nil_equal [Group.IsNilpotent V] {j : B →* A} (hj : Function.Surjective j)
    {f g : B →* V} (h : ∀ n : j.ker, f n = g n) : f = g := by
  apply MonoidHom.ext
  intro b
  obtain ⟨n,hn⟩ := captures hj (f.prod g) b
  exact (congrArg Prod.fst hn).symm.trans ((h n).trans (congrArg Prod.snd hn))

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Relative lifting over a superperfect quotient
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {D B E N : Type} [Group D] [Group B] [Group E] [Group N]
    {j : B →* D} {p : E →* B} {r : N →* E}

/-- A lift prescribed on the entire kernel. Its graph is normal in the
pullback. Quotienting by that graph gives a central extension of D. -/
theorem relative (h : Stallings.Lifts D) (hj : Function.Surjective j)
    (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E)
    (hi : Function.Injective (p.comp r)) (hk : (p.comp r).range = j.ker)
    [r.range.Normal] :
    ∃ k : B →* E, (∀ b, p (k b) = b) ∧ (∀ n, k (p (r n)) = r n) := by
  let R := r.range
  let q := QuotientGroup.mk' R
  have he (n) : j (p (r n)) = 1 :=
    MonoidHom.mem_ker.mp (hk.le (show p (r n) ∈ (p.comp r).range from ⟨n,rfl⟩))
  let v : E ⧸ R →* D := QuotientGroup.lift R (j.comp p) (by
    rintro _ ⟨n,rfl⟩
    exact he n)
  have he' (e) : v (q e) = j (p e) := rfl
  have hv : Function.Surjective v := by
    intro z
    obtain ⟨b,rfl⟩ := hj z
    obtain ⟨e,rfl⟩ := hp b
    exact ⟨q e,rfl⟩
  have hv' : v.ker ≤ Subgroup.center (E ⧸ R) := by
    intro a ha
    obtain ⟨e,rfl⟩ := QuotientGroup.mk'_surjective R a
    obtain ⟨n,hn⟩ := hk.ge (show p e ∈ j.ker from ha)
    have hq : q (r n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
    have hu : e * (r n)⁻¹ ∈ p.ker := by
      change p (r n) = p e at hn
      rw [MonoidHom.mem_ker,map_mul,map_inv,hn,mul_inv_cancel]
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective R y
    have ht := congrArg q (Subgroup.mem_center_iff.mp (hc hu) b)
    simp only [map_mul,map_inv,hq,inv_one,mul_one] at ht
    exact ht
  obtain ⟨s,hs⟩ := h v hv hv' (MonoidHom.id D)
  have exists_lift (b : B) : ∃ e, p e = b ∧ q e = s (j b) := by
    obtain ⟨e,heq⟩ := QuotientGroup.mk'_surjective R (s (j b))
    change q e = s (j b) at heq
    have ht : j (p e) = j b := (congrArg v heq).trans (DFunLike.congr_fun hs _)
    have hx : (p e)⁻¹*b ∈ j.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,ht,inv_mul_cancel]
    obtain ⟨n,hn⟩ := hk.ge hx
    change p (r n) = (p e)⁻¹*b at hn
    have hr : q (r n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨n,rfl⟩
    exact ⟨e*r n,by rw [map_mul,hn,mul_inv_cancel_left],by rw [map_mul,hr,mul_one,heq]⟩
  have detect (u w) (h₁ : p u = p w) (h₂ : q u = q w) : u = w := by
    have ha : u * w⁻¹ ∈ R := (QuotientGroup.eq_one_iff _).mp
      (show q (u * w⁻¹) = 1 by rw [map_mul,map_inv,h₂,mul_inv_cancel])
    obtain ⟨n,hn⟩ := ha
    have ht : n = 1 := hi (by rw [MonoidHom.comp_apply,hn,map_mul,map_inv,h₁,
      mul_inv_cancel,map_one])
    rw [ht,map_one] at hn
    exact mul_inv_eq_one.mp hn.symm
  choose z hz hz' using exists_lift
  let k : B →* E :=
    { toFun := z
      map_one' := detect _ _ (by rw [hz,map_one]) (by rw [hz',map_one,map_one,map_one])
      map_mul' := fun a b => detect _ _ (by rw [hz,map_mul,hz,hz])
        (by rw [hz',map_mul,map_mul,map_mul,hz',hz']) }
  refine ⟨k,hz,fun n => detect _ _ (hz _) ?_⟩
  change q (z _) = _
  rw [hz',he,map_one]
  exact ((QuotientGroup.eq_one_iff _).mpr (show r n ∈ R from ⟨_,rfl⟩)).symm

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Images of the two axes and the central multiplication map
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {B C D V : Type} [Group B] [Group C] [Group D] [Group V]
  {p : B →* D} {t : C →* D}

def first (p : B →* D) (t : C →* D) : pull p t →* B :=
  (MonoidHom.fst _ _).comp (pull p t).subtype

def second (p : B →* D) (t : C →* D) : pull p t →* C :=
  (MonoidHom.snd _ _).comp (pull p t).subtype

theorem first_onto (p : B →* D) (ht : Function.Surjective t) :
    Function.Surjective (first p t) := by
  intro b
  obtain ⟨c,hc⟩ := ht (p b)
  exact ⟨⟨(b,c),hc.symm⟩,rfl⟩

theorem second_onto (hp : Function.Surjective p) (t : C →* D) :
    Function.Surjective (second p t) := by
  intro c
  obtain ⟨b,hb⟩ := hp (t c)
  exact ⟨⟨(b,c),hb⟩,rfl⟩

def inc (p : B →* D) (t : C →* D) : p.ker × t.ker →* pull p t :=
  (common p t).ker.subtype.comp (axes p t).toMonoidHom

def axisL (p : B →* D) (t : C →* D) : p.ker →* pull p t :=
  (inc p t).comp (MonoidHom.inl _ _)

def axisR (p : B →* D) (t : C →* D) : t.ker →* pull p t :=
  (inc p t).comp (MonoidHom.inr _ _)

theorem split_axes (z : p.ker × t.ker) :
    inc p t z = axisL p t z.1 * axisR p t z.2 := by
  change _ = inc p t (z.1,1) * inc p t (1,z.2)
  rw [← map_mul]
  simp

theorem commute_axes (u : p.ker) (v : t.ker) :
    Commute (axisL p t u) (axisR p t v) := by
  change inc p t (u,1) * inc p t (1,v) = inc p t (1,v) * inc p t (u,1)
  rw [← map_mul,← map_mul]
  simp

variable (f : pull p t →* V)

abbrev left := (f.comp (axisL p t)).range
abbrev right := (f.comp (axisR p t)).range

theorem commute (u : left f) (v : right f) : Commute u.val v.val := by
  obtain ⟨a,ha⟩ := u.property
  obtain ⟨b,hb⟩ := v.property
  rw [← ha,← hb]
  exact (commute_axes a b).map f

def mult : (left f × right f) →* V where
  toFun z := z.1.val * z.2.val
  map_one' := one_mul _
  map_mul' a b := by
    change a.1.val * b.1.val * (a.2.val * b.2.val) =
      a.1.val * a.2.val * (b.1.val * b.2.val)
    rw [mul_assoc,← mul_assoc b.1.val,(commute f b.1 a.2).eq,mul_assoc,mul_assoc]

def part : (p.ker × t.ker) →* (left f × right f) :=
  (f.comp (axisL p t)).rangeRestrict.prodMap (f.comp (axisR p t)).rangeRestrict

theorem mult_part (z : p.ker × t.ker) : mult f (part f z) = f (inc p t z) := by
  rw [split_axes,map_mul]
  rfl

theorem mult_central : (mult f).ker ≤ Subgroup.center (left f × right f) := by
  rintro ⟨a,b⟩ h
  have he : a.val * b.val = 1 := h
  apply Subgroup.mem_center_iff.mpr
  rintro ⟨u,v⟩
  apply Prod.ext
  · apply Subtype.ext
    change u.val * a.val = a.val * u.val
    rw [eq_inv_of_mul_eq_one_left he]
    exact (commute f u b).inv_right.eq
  apply Subtype.ext
  change v.val * b.val = b.val * v.val
  rw [eq_inv_of_mul_eq_one_right he]
  exact (commute f a v).symm.inv_right.eq

end Parafree.Pro.Homology.Revised.Fibre

end
