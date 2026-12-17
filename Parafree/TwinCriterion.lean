module

public import Parafree.TwinAnchor
import Lean.Elab.Tactic.Omega

/-!
# Corrections on the two sides of each attachment
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid.Cover

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} {A : P.Grid} {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}

variable (V : A.Cover M) {r w : M.Q}


def pad (r : M.Q) (s : Bool) :=
  A.tint (V.proj r) s (T.j s (T.anchor M s r))

def word (r : M.Q) (s : Bool) (i : T.I) := P.graph.gen (T.ink F (V.proj r) s (.inl i))
def gen (r : M.Q) (s : Bool) := P.graph.gen (V.tag r s)

def value (r : M.Q) (b : T.P.B) := A.line (V.proj r) b

theorem pad_mem (r : M.Q) (s : Bool) :
    V.pad r s ∈ P.graph.par (P.cloud (V.proj r) s) := A.tint_mem _ _ _

theorem pad_step (r : M.Q) (s : Bool) (a : T.P.A) :
    V.pad r s = A.tint (V.proj r) s (T.j s a) * V.pad (r*T.base M (T.j s a)) s := by
  have hh := V.tested (V.proj r) s _ _ (T.anchor_step M s r a)
  rw [A.tint_mul] at hh
  rw [pad,pad,map_mul,V.base]
  exact hh

theorem pad_other (r : M.Q) (s : Bool) (a : T.P.A) :
    V.pad (r*T.base M (T.j s a)) s ∈ P.graph.par (P.cloud (V.proj r) s) := by
  have h := V.pad_mem (r*T.base M (T.j s a)) s
  rw [map_mul,V.base,← P.cloud_equal (T.port_same.mp (T.port_j F (V.proj r) s a))] at h
  exact h

theorem pad_gen (r : M.Q) (s : Bool) (i : T.I) :
    V.value r (T.j s (IsFreeGroup.of i)) *
      V.pad (r*T.base M (T.j s (IsFreeGroup.of i))) s = V.pad r s * V.word r s i := by
  rw [V.pad_step r s (IsFreeGroup.of i),value,A.tint_gen,word,mul_assoc,
    P.commute (V.pad_other _ _ _) (P.own_link _ _ _),← mul_assoc]

theorem shared (r : M.Q) (s : Bool) (i : T.I) :
    V.word (r*T.up M s) (!s) i = V.word r s i := by
  rw [word,map_mul,V.up,T.ink_shared];rfl

theorem word_comm (r : M.Q) (s : Bool) (i : T.I) :
    V.word r s i * V.gen r s = V.gen r s * V.word r s i :=
  P.graph.swap (P.graph.sym (P.own_link _ _ _))

theorem value_mul (r : M.Q) (a b : T.P.B) :
    V.value r (a*b) = V.value r a * V.value (r*T.base M a) b := by
  rw [value,A.mul,value,value,map_mul,V.base]

def jump (r : M.Q) (s : Bool) :=
  V.pad r s * V.gen r s * (V.pad (r*T.up M s) (!s))⁻¹

theorem jump_mul (r : M.Q) (s : Bool) :
    V.jump r s * V.pad (r*T.up M s) (!s) = V.pad r s * V.gen r s :=
  inv_mul_cancel_right _ _

end Parafree.Coherence.Twin.Stencil.Grid.Cover

end

/-!
## Verifying the stable-letter relations in the wreath product
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid.Cover

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} {A : P.Grid} {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}

variable (V : A.Cover M) {r w : M.Q}


open RegularWreathProduct

theorem jump_rev (r : M.Q) (s : Bool) :
    V.jump (r*T.up M s) (!s) = (V.jump r s)⁻¹ := by
  rw [jump,jump,gen,V.tag_back,T.up_rev,mul_inv_cancel_right,Bool.not_not,
    mul_inv_rev,mul_inv_rev,inv_inv,gen,P.graph.inv_gen,← mul_assoc]

theorem square (r : M.Q) (s : Bool) (i : T.I) :
    V.value r (T.j s (IsFreeGroup.of i)) *
      V.jump (r*T.base M (T.j s (IsFreeGroup.of i))) s =
    V.jump r s * V.value (r*T.up M s) (T.j (!s) (IsFreeGroup.of i)) := by
  apply mul_right_cancel (b :=
    V.pad (r*T.base M (T.j s (IsFreeGroup.of i))*T.up M s) (!s))
  rw [mul_assoc,V.jump_mul,← mul_assoc,V.pad_gen]
  rw [mul_assoc r,T.up_rel,← mul_assoc r,mul_assoc (V.jump r s),V.pad_gen,
    ← mul_assoc (V.jump r s),V.jump_mul,V.shared]
  have hg : V.gen (r*T.base M (T.j s (IsFreeGroup.of i))) s = V.gen r s := by
    rw [gen,V.tag_same];rfl
  rw [hg,mul_assoc,V.word_comm,← mul_assoc]

def horizontal : T.P.B →* (P.graph.Cox ≀ᵣ M.Q) :=
  Graph.pack (T.base M) V.value V.value_mul

def vertical : P.graph.Cox ≀ᵣ M.Q :=
  Graph.wrap (T.up M true) fun r => V.jump r true

theorem square_gen (i : T.I) :
    V.horizontal (T.j true (IsFreeGroup.of i)) * V.vertical =
    V.vertical * V.horizontal (T.j false (IsFreeGroup.of i)) := by
  refine Graph.wrap_ext (T.up_rel M true (IsFreeGroup.of i)) ?_
  intro r
  rw [Graph.wrap_mul,Graph.wrap_mul,horizontal,Graph.pack_run,Graph.pack_run,
    vertical,Graph.wrap_run,Graph.wrap_run]
  exact V.square r true i

theorem stable_relation (a : T.P.A) :
    V.horizontal (T.P.β a) = V.vertical * V.horizontal a.val * V.vertical⁻¹ := by
  have he : V.horizontal.comp (T.j true) =
      (MulAut.conj V.vertical).toMonoidHom.comp (V.horizontal.comp (T.j false)) := by
    apply IsFreeGroup.ext_hom
    intro i
    change V.horizontal (T.j true (IsFreeGroup.of i)) =
      V.vertical * V.horizontal (T.j false (IsFreeGroup.of i)) * V.vertical⁻¹
    rw [← V.square_gen,mul_inv_cancel_right]
  rw [← T.j_true a]
  exact DFunLike.congr_fun he a

end Parafree.Coherence.Twin.Stencil.Grid.Cover

end

/-!
## The global crossed homomorphism on the HNN extension
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid.Cover

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} {A : P.Grid} {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}

variable (V : A.Cover M) {r w : M.Q}


def motion : G →* P.graph.Cox ≀ᵣ M.Q :=
  (T.P.univ _ V.horizontal V.vertical V.stable_relation).choose

theorem motion_t : V.motion T.P.t = V.vertical :=
  (T.P.univ _ V.horizontal V.vertical V.stable_relation).choose_spec.1

theorem motion_i (b : T.P.B) : V.motion (T.P.i b) = V.horizontal b :=
  (T.P.univ _ V.horizontal V.vertical V.stable_relation).choose_spec.2 b

def path := Graph.Travel.byWreath V.motion (R := P.graph)

theorem state : V.path.state = M.π := by
  apply T.hom_eq
  · change (V.motion T.P.t).right = _
    rw [V.motion_t]
    rfl
  intro b
  change (V.motion (T.P.i b)).right = _
  rw [V.motion_i]
  rfl

theorem state_i (b : T.P.B) : V.path.state (T.P.i b) = T.base M b := by rw [V.state];rfl
theorem state_step (s : Bool) : V.path.state (T.step s) = T.up M s := by rw [V.state];rfl

theorem run_i (r : M.Q) (b : T.P.B) : V.path.run r (T.P.i b) = V.value r b := by
  change (V.motion (T.P.i b)).left r⁻¹ = _
  rw [V.motion_i,horizontal,Graph.pack_run]

theorem run_t (r : M.Q) : V.path.run r T.P.t = V.jump r true := by
  change (V.motion T.P.t).left r⁻¹ = _
  rw [V.motion_t,vertical,Graph.wrap_run]

theorem run_step (r : M.Q) (s : Bool) : V.path.run r (T.step s) = V.jump r s := by
  cases s
  · let z := r * (T.up M true)⁻¹
    have he : z * T.up M true = r := inv_mul_cancel_right _ _
    have hh := V.path.inv z (T.step true)
    rw [V.state_step,he,T.step_true,V.run_t,← V.jump_rev z true,he] at hh
    exact hh
  exact V.run_t r

theorem run_same (r : M.Q) :
    (fun b => V.path.run r (T.P.i b)) = A.line (V.proj r) :=
  funext (V.run_i r)

end Parafree.Coherence.Twin.Stencil.Grid.Cover

end

/-!
## Horizontal support and survival of a separating witness
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid.Cover

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} {A : P.Grid} {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}

variable (V : A.Cover M) {r w : M.Q}


theorem ht (r : M.Q) (b : T.P.B) : V.proj (r*V.path.state (T.P.i b)) =
    V.proj r*T.base F b := by rw [map_mul,V.state_i,V.base]

theorem pad_floor (r : M.Q) (s : Bool) :
    V.pad r s ∈ P.graph.par (floor T F (V.proj r)) :=
  P.graph.par_mono (P.cloud_sub _ _) (V.pad_mem _ _)

theorem run_floor (r : M.Q) (b : T.P.B) :
    V.path.run r (T.P.i b) ∈ P.graph.par (floor T F (V.proj r)) := by
  rw [V.run_i]
  exact A.inside _ _

theorem jump_floor (r : M.Q) (b : T.P.B) (t : Bool) :
    V.path.run r (T.P.i b) * V.pad (r*V.path.state (T.P.i b)) t ∈
      P.graph.par (floor T F (V.proj r)) := by
  apply Subgroup.mul_mem _ (V.run_floor _ _)
  have he := V.pad_floor (r*V.path.state (T.P.i b)) t
  rw [V.ht,← floor_eq (T := T) (F := F)
    (x := V.proj r) (y := V.proj r*T.base F b) ⟨b,rfl⟩] at he
  exact he

theorem no_red (r : M.Q) (s : Bool) {v : P.graph.Cox}
    (hv : v ∈ P.graph.par (floor T F (V.proj r)))
    {k : P.graph.Wall} (hk : k ∈ P.graph.cuts (V.pad r s) v) (w : M.Q) (t : Bool) :
    k.lab ≠ V.tag w t := by
  have hh := cuts_par hk ((P.graph.par _).mul_mem
    ((P.graph.par _).inv_mem (V.pad_floor r s)) hv)
  exact floor_not_red hh _ _

theorem matched (r : M.Q) (s t : Bool) (b : T.P.B)
    (e : V.tag r s = V.tag (r*V.path.state (T.P.i b)) t) :
    s = t ∧ T.base F b ∈ T.home F s := by
  rw [tag,tag,V.ht] at e
  exact P.clear.fiber (Sum.inl.inj e)

theorem pad_next (r : M.Q) (s : Bool) (b : T.P.B) (h : T.base F b ∈ T.home F s) :
    V.pad (r*V.path.state (T.P.i b)) s ∈ P.graph.par (P.cloud (V.proj r) s) := by
  have hh := V.pad_mem (r*V.path.state (T.P.i b)) s
  have he : T.coset F s (V.proj r) (V.proj r*T.base F b) := by
    rw [coset,inv_mul_cancel_left];exact h
  rw [V.ht,← P.cloud_equal he] at hh
  exact hh

theorem survives (r : M.Q) (s : Bool) (b : T.P.B) (h : T.base F b ∈ T.home F s)
    {k : P.graph.Wall} (hk : k ∈ P.graph.cuts 1 (A.line (V.proj r) b))
    (hn : k.lab ∉ P.cloud (V.proj r) s) :
    k ∈ P.graph.cuts (V.pad r s)
      (V.path.run r (T.P.i b) * V.pad (r*V.path.state (T.P.i b)) s) := by
  have h₁ : k ∉ P.graph.cuts 1 (V.pad r s) := fun he =>
    hn (cuts_par he (by rw [inv_one,one_mul];exact V.pad_mem r s))
  have h₂ : k ∉ P.graph.cuts (V.path.run r (T.P.i b))
      (V.path.run r (T.P.i b) * V.pad (r*V.path.state (T.P.i b)) s) := fun he =>
    hn (cuts_par he (by rw [inv_mul_cancel_left];exact V.pad_next r s b h))
  have hh := (P.graph.not_cuts _ _ _).mp h₂
  rw [P.graph.mem_cuts,← hh,← (P.graph.not_cuts _ _ _).mp h₁,V.run_i]
  exact hk

end Parafree.Coherence.Twin.Stencil.Grid.Cover

end

/-!
## The completed drawing of the symmetric splitting
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil.Grid.Cover

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    {P : T.Stencil K F} {A : P.Grid} {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}

variable {M : Stage G}

variable (V : A.Cover M) {r w : M.Q}


def drawing : T.Drawing P.graph M.Q where
  path := V.path
  tag := V.tag
  pad := V.pad
  bound := A.bound + Nat.card (T.Ink F)
  inj := by
    intro r
    rw [V.run_same r]
    exact A.inj _
  qc := by
    intro r
    rw [V.run_same r]
    exact (A.qc _).mono (Nat.le_add_right _ _)
  short := by
    intro r s
    rw [P.graph.gap_comm]
    have hh := (P.cloud_clique (V.proj r) s).bound (x := 1) (y := V.pad r s)
      (by rw [inv_one,one_mul];exact V.pad_mem _ _)
    exact hh.trans (Nat.le_add_left _ _)
  back := by
    intro r s
    rw [V.state_step,V.tag_back]
  jump := by
    intro r s
    rw [V.run_step,V.state_step,V.jump_mul]
    rfl
  stable := fun _ _ _ _ => P.stable _ _ _ _
  separate := fun _ _ _ _ h => P.separate h
  horizontal := fun r s t b _ hk w u => V.no_red r s (V.jump_floor r b t) hk w u
  initial := fun r s b _ hk => V.no_red r s (V.run_floor r b) hk r s
  orient := fun r s b t h => (V.matched r s t b h).1
  escape := by
    intro r s b hn e
    have hh := (V.matched r s s b e).2
    obtain ⟨k,hk,hz,he,hc⟩ := A.escape (V.proj r) s b hn hh
    exact ⟨k,V.survives r s b hh hk hz,he,hc⟩

end Parafree.Coherence.Twin.Stencil.Grid.Cover

end

/-!
## Specialness from a horizontal grid on one family of free layers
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


include A in
theorem special : VirtuallyCompactSpecial G := by
  obtain ⟨M,⟨V⟩⟩ := A.cover
  exact V.drawing.special

end Parafree.Coherence.Twin.Stencil.Grid

end
