module

public import Parafree.HmlTilesCosets
public import Parafree.HmlFibreResidual
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The three vertex orbits and their stabilizers in a cyclic free product
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta Adic.Star Adic.Star.Vertex Monoid.CoprodI MulAction
open Fibre

variable {q : ℕ}

abbrev Vert (q : ℕ) := Vertex (family q)
abbrev T (q : ℕ) := tree (family q)
abbrev Edge (q : ℕ) := (T q).Edge

open scoped Classical in
abbrev wordOf {ι : Type} {B : ι → Type} [∀ i, Group (B i)] (g : Monoid.CoprodI B) :=
  Word.equiv g

def center (g : X q) : Vert q := core (wordOf g⁻¹)
def peripheral (i : Bool) (g : X q) : Vert q := mark i g

theorem action_center (d g : X q) : d • center g = center (d*g) := by
  change core (turn d (wordOf g⁻¹)) = _
  rw [turn,center,mul_inv_rev]
  exact congrArg (fun x : X q => core (wordOf (x * d⁻¹))) (prod_word g⁻¹)

theorem action_peripheral (d g : X q) (i : Bool) :
    d • peripheral i g = peripheral i (d*g) := act_mark d i g

def vertices (q : ℕ) : Reps (X q) (Vert q) (Option Bool) where
  point := fun i => match i with
    | none => center 1
    | some j => peripheral j 1
  code := Star.index
  move := fun v => (shortest v).prod⁻¹
  hit v := by
    cases v with
    | core w =>
      change w.prod⁻¹ • center 1 = _
      rw [action_center,mul_one,center,inv_inv]
      exact congrArg core (word_prod w)
    | leaf i w h =>
      change w.prod⁻¹ • peripheral i 1 = _
      rw [action_peripheral,mul_one]
      exact (leaf_mark _ _ _).symm
  at_point g p := by
    cases p with
    | none => rfl
    | some i =>
      change Star.index (g • peripheral i 1) = some i
      rw [action_peripheral];rfl

theorem center_fixed (g : X q) (h : g • center (1 : X q) = center (1 : X q)) : g = 1 :=
  fixed_core h

theorem peripheral_fixed (g : X q) (i : Bool) :
    g • peripheral i (1 : X q) = peripheral i (1 : X q) ↔ ∃ a : Cp q, g = factor q i a := by
  rw [action_peripheral,mul_one,peripheral,peripheral,mark_eq]
  simp only [inv_one,one_mul]
  rfl

def stabEquiv (q : ℕ) (i : Bool) : Cp q ≃ (vertices q).U (some i) :=
  Equiv.ofBijective
    (fun a => (⟨factor q i a,mem_stabilizer_iff.mpr ((peripheral_fixed _ _).mpr ⟨a,rfl⟩)⟩ :
      (vertices q).U (some i))) (by
        constructor
        · intro a b h
          exact (fold_factor i a).symm.trans ((congrArg (fold q) (congrArg Subtype.val h)).trans
            (fold_factor i b))
        intro x
        obtain ⟨a,ha⟩ := (peripheral_fixed x.val i).mp (mem_stabilizer_iff.mp x.property)
        exact ⟨a,Subtype.ext ha.symm⟩)

def mult (q : ℕ) : Option Bool → ℕ
  | none => 1
  | some _ => q

theorem stabilizer_size [NeZero q] (i : Option Bool) :
    Nat.card ((vertices q).U i) = mult q i := by
  cases i with
  | none =>
    have he : (vertices q).U none = ⊥ := bot_unique (fun g hg =>
      center_fixed g (mem_stabilizer_iff.mp hg))
    rw [he]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  | some i =>
    rw [← Nat.card_congr (stabEquiv q i)]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod q)

theorem vertex_power [NeZero q] (g : X q) (v : Vert q) (h : g • v = v) : g^q = 1 := by
  cases v with
  | core w =>
    have he : g = 1 := fixed_core h
    rw [he,one_pow]
  | leaf i w hw =>
    rw [leaf_mark] at h
    obtain ⟨a,ha⟩ := fixed_mark h
    have hc : Nat.card (family q i) = q :=
      (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod q)
    have ht : a^q = 1 := (congrArg (fun r : ℕ => a^r) hc.symm).trans pow_card_eq_one'
    let u := w.prod⁻¹
    have he : (MulAut.conj u⁻¹) g = factor q i a := by
      change u⁻¹ * g * u⁻¹⁻¹ = _
      rw [inv_inv u]
      exact ha
    apply (MulAut.conj u⁻¹).injective
    rw [map_pow,he,← map_pow,ht,map_one,map_one]

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## Edge representatives in the barycentric subdivision
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta Adic.Star Adic.Star.Vertex Monoid.CoprodI MulAction
open Fibre

variable {q : ℕ}

theorem oriented (q : ℕ) :
    ∃ _ : MulAction (X q) (Edge q), (T q).Compatible (X q) ∧
      ∀ e : Edge q, stabilizer (X q) e = ⊥ := by
  exact Star.edges (MonoidHom.id (X q)) Function.injective_id

@[instance_reducible] def action (q : ℕ) : MulAction (X q) (Edge q) := (oriented q).choose
attribute [local instance] action

theorem compatible (q : ℕ) : (T q).Compatible (X q) := (oriented q).choose_spec.1
theorem edge_free (q : ℕ) (e : Edge q) : stabilizer (X q) e = ⊥ :=
  (oriented q).choose_spec.2 e

theorem edge_exists (q : ℕ) (i : Bool) :
    ∃ e : Edge q, (T q).src e = center (1 : X q) ∧ (T q).dst e = peripheral i 1 :=
  inc_edge _ _ ⟨wordOf (1 : X q)⁻¹,i,rfl,rfl⟩

def ray (q : ℕ) (i : Bool) := (edge_exists q i).choose

theorem ray_s (i : Bool) : (T q).src (ray q i) = center (1 : X q) :=
  (edge_exists q i).choose_spec.1
theorem ray_t (i : Bool) : (T q).dst (ray q i) = peripheral i (1 : X q) :=
  (edge_exists q i).choose_spec.2

theorem reach (e : Edge q) : ∃ g : X q, ∃ i : Bool, g • ray q i = e := by
  obtain ⟨w,i,hw,hi⟩ := edge_inc e
  refine ⟨w.prod⁻¹,i,(T q).edge_ext ?_ ?_⟩
  · rw [(compatible q).src_smul,ray_s,action_center,mul_one,hw,center,inv_inv,wordOf,word_prod]
  rw [(compatible q).dst_smul,ray_t,action_peripheral,mul_one,hi,peripheral,mark,
    inv_inv,word_prod]

theorem ray_index {i j : Bool} (g k : X q) (h : g • ray q i = k • ray q j) :
    i = j := by
  have he := congrArg (T q).dst h
  rw [(compatible q).dst_smul,(compatible q).dst_smul,ray_t,ray_t,action_peripheral,
    action_peripheral] at he
  exact mark_index he

def edgeReps (q : ℕ) : Reps (X q) (Edge q) Bool where
  point := ray q
  code e := (reach e).choose_spec.choose
  move e := (reach e).choose
  hit e := (reach e).choose_spec.choose_spec
  at_point g i := ray_index _ _ (reach (g • ray q i)).choose_spec.choose_spec

theorem edge_stab_size (q : ℕ) (i : Bool) : Nat.card ((edgeReps q).U i) = 1 := by
  rw [Reps.U,edge_free]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## The fibre product acts freely on all cells
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Fibre

attribute [local instance] action

def l : G →* X 3 := (MonoidHom.fst _ _).comp G.subtype
def r : G →* X 5 := (MonoidHom.snd _ _).comp G.subtype

@[instance_reducible] def onV₃ := MulAction.compHom (Vert 3) l
@[instance_reducible] def onV₅ := MulAction.compHom (Vert 5) r
@[instance_reducible] def onE₃ := MulAction.compHom (Edge 3) l
@[instance_reducible] def onE₅ := MulAction.compHom (Edge 5) r
attribute [local instance] onV₃ onV₅ onE₃ onE₅

theorem compatible₃ : (T 3).Compatible G :=
  ⟨fun g => (compatible 3).src_smul (l g),fun g => (compatible 3).dst_smul (l g)⟩

theorem compatible₅ : (T 5).Compatible G :=
  ⟨fun g => (compatible 5).src_smul (r g),fun g => (compatible 5).dst_smul (r g)⟩

theorem free_vertices : Free G (Vert 3 × Vert 5) := by
  intro g p hg
  have ha := vertex_power (l g) p.1 (congrArg Prod.fst hg)
  have hb := vertex_power (r g) p.2 (congrArg Prod.snd hg)
  apply G_tf g 15 (by decide)
  apply Subtype.ext
  apply Prod.ext
  · change l g ^ 15 = 1
    rw [show 15 = 3*5 from rfl,pow_mul,ha,one_pow]
  change r g ^ 15 = 1
  rw [show 15 = 5*3 from rfl,pow_mul,hb,one_pow]

theorem free_h : Free G (Edge 3 × Vert 5) := by
  intro g p hg
  have he : g • p.1 = p.1 := congrArg Prod.fst hg
  exact free_vertices g ((T 3).src p.1,p.2) (Prod.ext
    ((compatible₃.src_smul g p.1).symm.trans (congrArg (T 3).src he)) (show g • p.2 = p.2 from congrArg Prod.snd hg))

theorem free_v : Free G (Vert 3 × Edge 5) := by
  intro g p hg
  have he : g • p.2 = p.2 := congrArg Prod.snd hg
  exact free_vertices g (p.1,(T 5).src p.2) (Prod.ext (show g • p.1 = p.1 from congrArg Prod.fst hg)
    ((compatible₅.src_smul g p.2).symm.trans (congrArg (T 5).src he)))

theorem free_lines : Free G (Line (T 3) (T 5)) := by
  rintro g (p|p) h
  · exact free_h g p (Sum.inl.inj h)
  exact free_v g p (Sum.inr.inj h)

theorem free_squares : Free G (Square (T 3) (T 5)) := by
  intro g p hg
  have he : g • p.2 = p.2 := congrArg Prod.snd hg
  exact free_h g (p.1,(T 5).src p.2) (Prod.ext (show g • p.1 = p.1 from congrArg Prod.fst hg)
    ((compatible₅.src_smul g p.2).symm.trans (congrArg (T 5).src he)))

end Parafree.Pro.Homology.Revised.Tiles

end
