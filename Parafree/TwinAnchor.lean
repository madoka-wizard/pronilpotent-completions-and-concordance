module

public import Parafree.CoxAtlas
public import Parafree.TwinFar
public import Parafree.TwinSpecial
import Lean.Elab.Tactic.Omega

/-!
# Packing a right cocycle into a regular wreath product
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {D : Type w} [Group D]


def wrap (x : Q) (f : Q → D) : D ≀ᵣ Q := ⟨fun z => f z⁻¹,x⟩

omit [Group D] in
theorem wrap_ext {a b : D ≀ᵣ Q} (h : a.right = b.right)
    (k : ∀ q : Q, a.left q⁻¹ = b.left q⁻¹) : a = b := by
  refine RegularWreathProduct.ext ?_ h
  funext z
  simpa only [inv_inv] using k z⁻¹

omit [Group D] in
@[simp] theorem wrap_right (x : Q) (f : Q → D) : (wrap x f).right = x := rfl
omit [Group D] in
@[simp] theorem wrap_run (x : Q) (f : Q → D) (q : Q) :
    (wrap x f).left q⁻¹ = f q := by rw [wrap];dsimp only;rw [inv_inv]

theorem wrap_mul (a b : D ≀ᵣ Q) (q : Q) :
    (a*b).left q⁻¹ = a.left q⁻¹ * b.left (q*a.right)⁻¹ := by
  rw [RegularWreathProduct.mul_left,Pi.mul_apply,mul_inv_rev]

def pack (p : G →* Q) (f : Q → G → D)
    (hm : ∀ q a b, f q (a*b) = f q a * f (q*p a) b) : G →* D ≀ᵣ Q where
  toFun g := wrap (p g) (fun q => f q g)
  map_one' := by
    refine wrap_ext (map_one _) ?_
    intro q
    have e := hm q 1 1
    rw [map_one,mul_one,mul_one] at e
    rw [wrap_run]
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  map_mul' := by
    intro a b
    refine wrap_ext (map_mul p _ _) ?_
    intro q
    rw [wrap_mul,wrap_right,wrap_run,wrap_run,wrap_run,hm]

theorem pack_run (p : G →* Q) (f : Q → G → D)
    (hm : ∀ q a b, f q (a*b) = f q a * f (q*p a) b) (g : G) (q : Q) :
    (pack p f hm g).left q⁻¹ = f q g := wrap_run (p g) (fun q => f q g) q

theorem Clique.finite {S : Type u} [Finite S] {R : Graph S} {A : Set S} (ha : R.Clique A) :
    Finite (R.par A) := by
  apply Set.finite_coe_iff.mpr
  apply (finite_ball (1 : R.Cox) (Nat.card S)).subset
  intro x hx
  exact mem_ball.mpr (ha.bound (by rw [inv_one,one_mul];exact hx))

end Parafree.Special.Graph

end

/-!
## The horizontal data needed before constructing corrections
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


structure Grid where
  line : F.Q → T.P.B → P.graph.Cox
  mul : ∀ x a b, line x (a*b) = line x a * line (x*T.base F a) b
  inside : ∀ x b, line x b ∈ P.graph.par (floor T F x)
  inj : ∀ x, Function.Injective (line x)
  bound : ℕ
  qc : ∀ x, P.graph.QC (Set.range (line x)) bound
  attach : ∀ x s (i : T.I), ∃ d ∈ P.graph.par (P.cloud x s),
    line x (T.j s (IsFreeGroup.of i)) = d * P.graph.gen (T.ink F x s (.inl i))
  escape : ∀ x s b, b ∉ T.J s → T.base F b ∈ T.home F s →
    ∃ k ∈ P.graph.cuts 1 (line x b), k.lab ∉ P.cloud x s ∧
      ¬P.graph.adj (T.red F x s) k.lab ∧
      P.graph.Clique (P.graph.link (T.red F x s) ∩ P.graph.link k.lab)

theorem own_out (x : F.Q) (s : Bool) (i : T.I) :
    T.ink F x s (.inl i) ∉ P.cloud x s := by
  rintro ⟨y,h,k,e⟩
  have he := (P.clear.ink h.same e).2.1
  cases s <;> contradiction

theorem commute {r : P.graph.Cox} (hr : r ∈ P.graph.par (P.cloud x s))
    (hl : l ∈ P.graph.link (T.red F x s)) :
    P.graph.gen l * r = r * P.graph.gen l :=
  P.graph.star_comm _ (P.graph.par_mono
    (fun _ hm => Or.inr (P.graph.sym (P.cloud_adj hm hl))) hr)

theorem own_link (x : F.Q) (s : Bool) (i : T.I) :
    T.ink F x s (.inl i) ∈ P.graph.link (T.red F x s) :=
  P.red_iff.mpr (T.owner_ink _ _ _ _)

end Parafree.Coherence.Twin.Stencil

end

/-!
## Recording all correction coordinates in a further finite quotient
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} (A : P.Grid) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}


open Stage

def tint (x : F.Q) (s : Bool) (b : T.P.B) : P.graph.Cox :=
  P.graph.keep (P.cloud x s) (A.line x b)

theorem tint_mem (x : F.Q) (s : Bool) (b : T.P.B) :
    A.tint x s b ∈ P.graph.par (P.cloud x s) := P.graph.keep_in _ _

theorem tint_mul (x : F.Q) (s : Bool) (u : T.P.A) (b : T.P.B) :
    A.tint x s (T.j s u * b) = A.tint x s (T.j s u) *
      A.tint (x*T.base F (T.j s u)) s b := by
  have he := P.cloud_equal (T.port_same.mp (T.port_j F x s u))
  rw [tint,A.mul,map_mul,tint,tint,← he]

theorem tint_gen (x : F.Q) (s : Bool) (i : T.I) :
    A.line x (T.j s (IsFreeGroup.of i)) =
      A.tint x s (T.j s (IsFreeGroup.of i)) * P.graph.gen (T.ink F x s (.inl i)) := by
  obtain ⟨d,hd,he⟩ := A.attach x s i
  rw [tint,he,map_mul,P.graph.keep_fix hd,Graph.keep,Graph.lift_gen,
      if_neg (P.own_out _ _ _),mul_one]

def detect (x : F.Q) (s : Bool) (M : Stage G) : Prop :=
  ∀ a b, T.base M a = T.base M b → A.tint x s a = A.tint x s b

theorem detect_one (x : F.Q) (s : Bool) : Eventually (A.detect x s) := by
  let C := P.cloud x s
  let _ := (P.cloud_clique x s).finite
  let f : F.Q → T.P.B → P.graph.par C :=
    fun z b => ⟨P.graph.keep C (A.line z b),P.graph.keep_in _ _⟩
  have hm : ∀ z a b, f z (a*b) = f z a * f (z*T.base F a) b := by
    intro z a b
    apply Subtype.ext
    exact (congrArg (P.graph.keep C) (A.mul z a b)).trans (map_mul _ _ _)
  let w := Graph.pack (T.base F) f hm
  obtain ⟨Y,_,_,k,hk⟩ := T.finite_extension w
  let N : Stage G := {Q := Y,π := k}
  refine ⟨N,?_⟩
  intro M he a b h
  have hu : w a = w b := hk _ _ (he h)
  have hh : f x a = f x b := by
    rw [← Graph.pack_run (T.base F) f hm a x,← Graph.pack_run (T.base F) f hm b x]
    exact congrArg (fun r : P.graph.par C ≀ᵣ F.Q => r.left x⁻¹) hu
  exact congrArg Subtype.val hh

end Parafree.Coherence.Twin.Stencil.Grid

end

/-!
## Factoring the finite correction states over the original action
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} (A : P.Grid) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}


structure Cover (M : Stage G) where
  proj : M.Q →* F.Q
  commute : ∀ g, proj (M.π g) = F.π g
  tested : ∀ x s, A.detect x s M

theorem cover : ∃ M, Nonempty (A.Cover M) := by
  obtain ⟨N,hN⟩ := (Stage.Eventually.all (fun x =>
    Stage.Eventually.all (fun s => A.detect_one x s))).get
  let M := F.prod N
  let p : M.Q →* F.Q := MonoidHom.fst _ _
  refine ⟨M,⟨⟨p,fun _ => rfl,?_⟩⟩⟩
  intro x s a b he
  exact hN x s _ _ (T.refine_base (F.prod_right N) he)

namespace Cover

variable {A} (V : A.Cover M)

@[simp] theorem base (b : T.P.B) : V.proj (T.base M b) = T.base F b :=
  V.commute _

@[simp] theorem up (s : Bool) : V.proj (T.up M s) = T.up F s :=
  V.commute _

def tag (r : M.Q) (s : Bool) := T.red F (V.proj r) s

theorem tag_back (r : M.Q) (s : Bool) :
    V.tag (r*T.up M s) (!s) = V.tag r s := by
  rw [tag,tag,map_mul,V.up,red,red,T.port_rev]

theorem tag_same (r : M.Q) (s : Bool) (a : T.P.A) :
    V.tag (r*T.base M (T.j s a)) s = V.tag r s := by
  rw [tag,tag,map_mul,V.base,red,red,← T.port_j]

end Cover

end Parafree.Coherence.Twin.Stencil.Grid

end

/-!
## Choosing an origin in each coset of an edge subgroup
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


theorem origin (F : Stage G) (s : Bool) (x : F.Q) :
    ∃ a : T.P.A, x*T.base F (T.j s a) = (T.port F x s).out * (T.offset F s)⁻¹ := by
  rw [← T.coset_iff,← T.port_same]
  conv_rhs => rw [port,inv_mul_cancel_right]
  exact (Quotient.out_eq' _).symm

def anchor (F : Stage G) (s : Bool) (x : F.Q) := (T.origin F s x).choose

theorem anchor_eq (F : Stage G) (s : Bool) (x : F.Q) :
    x*T.base F (T.j s (T.anchor F s x)) =
      (T.port F x s).out * (T.offset F s)⁻¹ := (T.origin F s x).choose_spec

theorem anchor_step (F : Stage G) (s : Bool) (x : F.Q) (a : T.P.A) :
    T.base F (T.j s (T.anchor F s x)) =
    T.base F (T.j s a * T.j s (T.anchor F s (x*T.base F (T.j s a)))) := by
  apply mul_left_cancel (a := x)
  rw [map_mul,← mul_assoc,T.anchor_eq,T.anchor_eq,← T.port_j]

end Parafree.Coherence.Twin

end
