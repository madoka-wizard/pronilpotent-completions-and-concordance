module

public import Parafree.ProTests
import Lean.Elab.Tactic.Omega

/-!
# Acyclic systems of equations and homomorphisms with central difference
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {C I A G Q : Type} [Group A] [Group G] [Group Q]

/-- Words use one copy of each coefficient letter and one copy of each variable. -/
abbrev Word (C I : Type) := FreeGroup (C ⊕ I)

def evaluate (c : C → G) (x : I → G) : Word C I →* G :=
  FreeGroup.lift (Sum.elim c x)

@[simp] theorem eval_const (c : C → G) (x : I → G) (a : C) :
    evaluate c x (FreeGroup.of (Sum.inl a)) = c a := by simp [evaluate]

@[simp] theorem eval_var (c : C → G) (x : I → G) (i : I) :
    evaluate c x (FreeGroup.of (Sum.inr i)) = x i := by simp [evaluate]

theorem eval_comp (f : G →* Q) (c : C → G) (x : I → G) :
    f.comp (evaluate c x) = evaluate (f ∘ c) (f ∘ x) := by
  apply FreeGroup.ext_hom
  rintro (a|i) <;> simp

theorem eval_map (f : G →* Q) (c : C → G) (x : I → G) (w : Word C I) :
    f (evaluate c x w) = evaluate (f ∘ c) (f ∘ x) w :=
  DFunLike.congr_fun (eval_comp f c x) w

/-- Exponent sums of the variables, forgetting all coefficient letters. -/
def exponent (C I : Type) : Word C I →* Abelianization (FreeGroup I) :=
  evaluate (fun _ => 1) (fun i => Abelianization.of (FreeGroup.of i))

def Balanced (w : I → Word C I) : Prop := ∀ i, exponent C I (w i) = 1

def Solves (c : C → G) (w : I → Word C I) (x : I → G) : Prop :=
  ∀ i, x i = evaluate c x (w i)

/-- Any finite system with zero variable exponent sums has a unique solution.
The coefficient alphabet can be arbitrary, since each word has finite length. -/
def IsAC (G : Type) [Group G] : Prop :=
  ∀ {C I : Type} [Finite I] (c : C → G) (w : I → Word C I), Balanced w → ∃! x, Solves c w x

def IsClosure (j : A →* G) : Prop :=
  IsAC G ∧ ∀ (Q : Type) [Group Q], IsAC Q →
    ∀ f : A →* Q, ∃! g : G →* Q, g.comp j = f

theorem Solves.map {c : C → G} {w : I → Word C I} {x : I → G}
    (h : Solves c w x) (f : G →* Q) : Solves (f ∘ c) w (f ∘ x) := by
  intro i
  exact (congrArg f (h i)).trans (eval_map f _ _ _)

theorem kill_balanced {B : Type} [CommGroup B] {w : Word C I}
    (hw : exponent C I w = 1) (f : Word C I →* B)
    (hf : ∀ a : C, f (FreeGroup.of (Sum.inl a)) = 1) : f w = 1 := by
  let g := FreeGroup.lift (fun i : I => f (FreeGroup.of (Sum.inr i)))
  have he : f = (Abelianization.lift g).comp (exponent C I) := by
    apply FreeGroup.ext_hom
    rintro (a|i)
    · simp [exponent,hf]
    · simp [exponent,g]
  rw [he,MonoidHom.comp_apply,hw,map_one]

/-- If two homomorphisms agree modulo the center, their difference is a character. -/
def difference (f g : A →* Q) (h : ∀ a, f a * (g a)⁻¹ ∈ Subgroup.center Q) :
    A →* Subgroup.center Q where
  toFun a := ⟨_,h a⟩
  map_one' := Subtype.ext (show f 1 * (g 1)⁻¹ = 1 by rw [map_one,map_one,inv_one,mul_one])
  map_mul' a b := by
    apply Subtype.ext
    change f (a*b) * (g (a*b))⁻¹ = f a * (g a)⁻¹ * (f b * (g b)⁻¹)
    have hc := Subgroup.mem_center_iff.mp (h b) (g a)⁻¹
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc (f a) (g a)⁻¹,hc]
    simp only [mul_assoc]

theorem difference_one {f g : A →* Q} {h : ∀ a, f a * (g a)⁻¹ ∈ Subgroup.center Q}
    {x : A} : difference f g h x = 1 ↔ f x = g x :=
  ⟨fun he => mul_inv_eq_one.mp (congrArg Subtype.val he),
   fun he => Subtype.ext (mul_inv_eq_one.mpr he)⟩

scoped instance centerComm (Q : Type) [Group Q] : CommGroup (Subgroup.center Q) where
  __ := (Subgroup.center Q).toGroup
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)

theorem central_eval {c : C → Q} {x y : I → Q}
    (hd : ∀ z, evaluate c x z * (evaluate c y z)⁻¹ ∈ Subgroup.center Q)
    {w : Word C I} (hw : exponent C I w = 1) : evaluate c x w = evaluate c y w := by
  apply (difference_one (h := hd)).mp
  exact kill_balanced hw (difference _ _ hd)
    (fun a => (difference_one (h := hd) (x := FreeGroup.of (Sum.inl a))).mpr
      ((eval_const c x a).trans (eval_const c y a).symm))

theorem abelian_eval {B : Type} [CommGroup B] (c : C → B) (x y : I → B)
    {w : Word C I} (hw : exponent C I w = 1) : evaluate c x w = evaluate c y w :=
  central_eval (fun _ => Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _)) hw

end Parafree.Pro.Homology.Acyclic
