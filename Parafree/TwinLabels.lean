module

public import Parafree.TwinClasses
public import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega

/-!
# Recording a stable transition by a cyclic group of order three
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


open RegularWreathProduct

abbrev Lamp := Multiplicative (ZMod 3)

def pulse (s : Bool) : Lamp := if s then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (-1)

theorem pulse_ne (s : Bool) : pulse s ≠ 1 := by cases s <;> decide

theorem pulse_inj : Function.Injective pulse := by
  intro s t
  cases s <;> cases t <;> decide

theorem pulse_inv : (pulse true)⁻¹ = pulse false := rfl

def markStep (F : Stage G) : Lamp ≀ᵣ F.Q :=
  ⟨fun x => if x ∈ T.home F true then pulse true else 1,T.up F true⟩

def markBase (F : Stage G) : T.P.B →* Lamp ≀ᵣ F.Q where
  toFun b := ⟨1,T.base F b⟩
  map_one' := RegularWreathProduct.ext rfl (map_one _)
  map_mul' := by
    intro a b
    refine RegularWreathProduct.ext ?_ (map_mul (T.base F) a b)
    funext x
    exact (one_mul (1 : Lamp)).symm

theorem mark_rel (F : Stage G) (a : T.P.A) :
    T.markBase F (T.P.β a) = T.markStep F * T.markBase F a.val * (T.markStep F)⁻¹ := by
  apply mul_right_cancel (b := T.markStep F)
  rw [inv_mul_cancel_right,← T.j_true a]
  refine RegularWreathProduct.ext ?_ (T.up_rel F true a)
  funext x
  rw [mul_left,mul_left,Pi.mul_apply,Pi.mul_apply]
  have he : T.base F (T.j true a) ∈ T.home F true := T.home_iff.mpr ⟨a,rfl⟩
  have hh : (T.base F (T.j true a))⁻¹*x ∈ T.home F true ↔ x ∈ T.home F true :=
    (T.home F true).mul_mem_cancel_left ((T.home F true).inv_mem he)
  change 1 * (if (T.base F (T.j true a))⁻¹*x ∈ T.home F true then pulse true else 1)
    = (if x ∈ T.home F true then pulse true else 1) * 1
  rw [one_mul,mul_one,if_congr hh rfl rfl]

def lights (F : Stage G) : G →* Lamp ≀ᵣ F.Q :=
  (T.P.univ _ (T.markBase F) (T.markStep F) (T.mark_rel F)).choose

theorem lights_t (F : Stage G) : T.lights F T.P.t = T.markStep F :=
  (T.P.univ _ (T.markBase F) (T.markStep F) (T.mark_rel F)).choose_spec.1

theorem lights_base (F : Stage G) (b : T.P.B) : T.lights F (T.P.i b) = T.markBase F b :=
  (T.P.univ _ (T.markBase F) (T.markStep F) (T.mark_rel F)).choose_spec.2 b

def lit (F : Stage G) : Stage G where
  Q := Lamp ≀ᵣ F.Q
  π := T.lights F

theorem lamp_step (F : Stage G) (s : Bool) (x : F.Q) :
    (T.lights F (T.step s)).left x =
      if (T.offset F s)⁻¹*x ∈ T.home F true then pulse s else 1 := by
  cases s
  · rw [T.step_false,map_inv,T.lights_t,inv_left]
    dsimp only [Pi.inv_apply]
    have he : (T.offset F false)⁻¹ = T.up F true := by
      change (T.up F (!true))⁻¹ = T.up F true
      rw [T.up_rev,inv_inv]
    rw [he,markStep]
    dsimp only
    split <;> simp only [inv_one,pulse_inv]
  rw [T.step_true,T.lights_t,show T.offset F true = 1 from rfl,inv_one,one_mul]
  rfl

end Parafree.Coherence.Twin

end

/-!
## The refined quotient distinguishes both signs and all neighbouring layers
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


open RegularWreathProduct

theorem hom_eq {M : Type u} [Group M] {f k : G →* M} (ht : f T.P.t = k T.P.t)
    (hb : ∀ b, f (T.P.i b) = k (T.P.i b)) : f = k := by
  let V : Subgroup G :=
    { carrier := {g | f g = k g}
      one_mem' := by change f 1 = k 1;rw [map_one,map_one]
      mul_mem' := by
        intro a b ha hb
        change f (a*b) = k (a*b)
        rw [map_mul,map_mul,show f a = k a from ha,show f b = k b from hb]
      inv_mem' := by
        intro a ha
        change f a⁻¹ = k a⁻¹
        rw [map_inv,map_inv,show f a = k a from ha] }
  have hv : V = ⊤ := T.P.gen V ht hb
  exact MonoidHom.ext fun g => show g ∈ V from hv.symm ▸ Subgroup.mem_top g

theorem lit_refines (F : Stage G) : (T.lit F).Refines F := by
  have he : RegularWreathProduct.rightHom.comp (T.lights F) = F.π := by
    apply T.hom_eq
    · rw [MonoidHom.comp_apply,T.lights_t];rfl
    intro b
    rw [MonoidHom.comp_apply,T.lights_base];rfl
  intro x y e
  rw [← he]
  exact congrArg RegularWreathProduct.right (show T.lights F x = T.lights F y from e)

theorem lamp_test (F : Stage G) (s : Bool) :
    (T.lights F (T.step s)).left (T.offset F s) = pulse s := by
  rw [T.lamp_step,inv_mul_cancel,if_pos (Subgroup.one_mem _)]

theorem lit_home (F : Stage G) (b : T.P.B) (s : Bool)
    (hb : T.base F b ∈ T.home F s) : T.base (T.lit F) b ∈ T.home (T.lit F) s := by
  obtain ⟨a,ha,e⟩ := hb
  refine ⟨a,ha,?_⟩
  change T.lights F (T.P.i a) = T.lights F (T.P.i b)
  rw [T.lights_base,T.lights_base]
  exact RegularWreathProduct.ext rfl e

theorem lit_clear (F : Stage G) : T.Clear (T.lit F) where
  height := by
    intro s b he
    change T.lights F (T.step s) = T.lights F (T.P.i b) at he
    have hh := T.lamp_test F s
    rw [he,T.lights_base] at hh
    exact pulse_ne s hh.symm
  overlap := by
    intro b c s t he
    change T.lights F (T.P.i b) * T.lights F (T.step t) =
      T.lights F (T.step s) * T.lights F (T.P.i c) at he
    rw [T.lights_base,T.lights_base] at he
    have h := congrArg (fun w : Lamp ≀ᵣ F.Q => w.left (T.offset F s)) he
    change 1 * (T.lights F (T.step t)).left ((T.base F b)⁻¹ * T.offset F s) =
      (T.lights F (T.step s)).left (T.offset F s) * 1 at h
    rw [one_mul,mul_one,T.lamp_test,T.lamp_step] at h
    split at h
    · rename_i hn
      have hh := pulse_inj h
      subst t
      rw [← mul_assoc,T.home_offset] at hn
      exact ⟨rfl,T.lit_home _ _ _ ((T.home F s).inv_mem_iff.mp hn)⟩
    exact False.elim (pulse_ne s h.symm)

theorem get_clear {P : Stage G → Prop} (hp : Eventually P) :
    ∃ F, T.Clear F ∧ P F := by
  obtain ⟨K,hK⟩ := hp
  exact ⟨T.lit K,T.lit_clear K,hK _ (T.lit_refines K)⟩

end Parafree.Coherence.Twin

end

/-!
## The intersection of two distinct layers is supported on just one edge class
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


variable {T}

theorem Clear.ne (h : T.Clear F) (x : F.Q) (s : Bool) : ¬T.same F x (x*T.up F s) := by
  rintro ⟨b,hb⟩
  exact h.height s b (mul_left_cancel hb.symm)

theorem Clear.common (h : T.Clear F) (hxy : T.same F x y)
    (hu : T.same F (x*T.up F s) (y*T.up F t)) :
    s = t ∧ T.coset F s x y := by
  obtain ⟨b,rfl⟩ := hxy
  obtain ⟨c,hc⟩ := hu
  rw [mul_assoc,mul_assoc] at hc
  obtain ⟨hs,hb⟩ := h.overlap b c s t (mul_left_cancel hc.symm)
  exact ⟨hs,by rw [coset,inv_mul_cancel_left];exact hb⟩

theorem Clear.ports (h : T.Clear F) (hxy : T.same F x y)
    (he : T.port F x s = T.port F y t) : s = t ∧ T.coset F s x y := by
  by_cases hn : s = t
  · subst t
    exact ⟨rfl,T.port_same.mp he⟩
  have hh : (!t) = s := by cases s <;> cases t <;> simp_all
  rw [← T.port_rev F y t,hh] at he
  exact False.elim (h.ne y t (hxy.sym.trans (T.same_of_coset (T.port_same.mp he))))

theorem Clear.fiber (h : T.Clear F)
    (he : T.port F x s = T.port F (x*T.base F b) t) :
    s = t ∧ T.base F b ∈ T.home F s := by
  obtain ⟨e,hm⟩ := h.ports ⟨b,rfl⟩ he
  exact ⟨e,by rwa [coset,inv_mul_cancel_left] at hm⟩

end Parafree.Coherence.Twin

end

/-!
## A finite alphabet with two occurrences of each shared horizontal label
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


abbrev Ink (F : Stage G) :=
  T.Ports F ⊕ ((F.Q × T.I) ⊕ (F.Q × Bool × ↥T.P.comp.S))

instance finiteInk (F : Stage G) : Finite (T.Ink F) := by
  let _ := T.P.comp.finite.to_subtype
  unfold Ink Ports
  infer_instance

def red (F : Stage G) (x : F.Q) (s : Bool) : T.Ink F := .inl (T.port F x s)

def ink (F : Stage G) (x : F.Q) (s : Bool) : T.P.X → T.Ink F
  | .inl a => .inr (.inl (x*T.offset F s,a))
  | .inr a => .inr (.inr (x,s,a))

def owner (F : Stage G) : T.Ink F → Option (T.Ports F)
  | .inr (.inl (x,_)) => some (QuotientGroup.mk x)
  | _ => none

theorem ink_shared (F : Stage G) (x : F.Q) (s : Bool) (a : T.I) :
    T.ink F (x*T.up F s) (!s) (.inl a) = T.ink F x s (.inl a) := by
  rw [ink,mul_assoc,T.offset_up];rfl

theorem owner_ink (F : Stage G) (x : F.Q) (s : Bool) (a : T.I) :
    T.owner F (T.ink F x s (.inl a)) = some (T.port F x s) := rfl

theorem owner_red (F : Stage G) (x : F.Q) (s : Bool) :
    T.owner F (T.red F x s) = none := rfl

theorem ink_not_red (x y : F.Q) (s t : Bool) (i : T.P.X) :
    T.ink F x s i ≠ T.red F y t := by cases i <;> simp [ink,red]

theorem ink_cases {i k : T.P.X} (he : T.ink F x s i = T.ink F y t k) :
    (x = y ∧ s = t ∧ i = k) ∨ (y = x*T.up F s ∧ t = (!s) ∧ i = k) := by
  cases i with
  | inr i =>
    cases k <;> simp [ink] at he
    exact Or.inl ⟨he.1,he.2.1,congrArg Sum.inr he.2.2⟩
  | inl i =>
    cases k with
    | inr k => simp [ink] at he
    | inl k =>
      have hh := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))
      by_cases hs : s = t
      · subst t
        exact Or.inl ⟨mul_right_cancel hh.1,rfl,congrArg Sum.inl hh.2⟩
      have ht : t = (!s) := by cases t <;> cases s <;> simp_all
      subst t
      right
      refine ⟨mul_right_cancel (b := T.offset F (!s)) ?_,rfl,congrArg Sum.inl hh.2⟩
      rw [mul_assoc,T.offset_up]
      exact hh.1.symm

variable {T}

theorem Clear.ink {i k : T.P.X} (h : T.Clear F) (hxy : T.same F x y)
    (he : T.ink F x s i = T.ink F y t k) : x = y ∧ s = t ∧ i = k := by
  rcases T.ink_cases he with he|⟨rfl,_⟩
  · exact he
  exact False.elim (h.ne _ _ hxy)

end Parafree.Coherence.Twin

end
