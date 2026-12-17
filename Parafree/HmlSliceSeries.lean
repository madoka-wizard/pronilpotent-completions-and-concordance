module

public import Parafree.ProThrough
public import Parafree.HmlBarGeneration
public import Parafree.HmlSliceCosets
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Finite subnormal series with infinite cyclic factors
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


/-- Each step is the kernel of an epimorphism to the infinite cyclic group.
The two subgroups are always written inside the same ambient group. -/
inductive Series {G : Type} [Group G] : Subgroup G → Subgroup G → Prop
  | nil (A) : Series A A
  | step {A B : Subgroup G} (χ : A →* Multiplicative ℤ) (hs : Function.Surjective χ)
      (tail : Series (χ.ker.map A.subtype) B) : Series A B

variable {A B C : Subgroup G}

theorem Series.le (h : Series A B) : B ≤ A := by
  induction h with
  | nil => exact le_rfl
  | step _ _ _ ih => exact ih.trans (Subgroup.map_subtype_le _)

theorem Series.trans (h : Series A B) (k : Series B C) : Series A C := by
  induction h with
  | nil => exact k
  | step χ hs _ ih => exact .step χ hs (ih k)

theorem Series.map {Q : Type} [Group Q] (h : Series A B) (f : G →* Q) (hf : f.ker ≤ B) :
    Series (A.map f) (B.map f) := by
  induction h with
  | nil => exact .nil _
  | @step A B χ hs ht ih =>
    let t := f.subgroupMap A
    have hk : t.ker ≤ χ.ker := by
      intro a ha
      have hh : a.val ∈ χ.ker.map A.subtype := ht.le (hf (show f a.val = 1 from
        congrArg Subtype.val (show t a = 1 from ha)))
      exact (Subgroup.mem_map_iff_mem A.subtype_injective).mp hh
    obtain ⟨ψ,_,he⟩ := Pro.through t χ (MonoidHom.id _) hk (f.subgroupMap_surjective A)
    have hψ (a : A) : ψ (t a) = χ a := he _ _ rfl
    have ho : Function.Surjective ψ := by
      intro z
      obtain ⟨u,rfl⟩ := hs z
      exact ⟨t u,hψ u⟩
    have hh : ψ.ker.map (A.map f).subtype = (χ.ker.map A.subtype).map f := by
      ext z
      constructor
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨a,rfl⟩ := f.subgroupMap_surjective A b
        change ψ (t a) = 1 at hb
        rw [hψ] at hb
        exact ⟨a.val,⟨a,hb,rfl⟩,rfl⟩
      rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨t a,(hψ a).trans ha,rfl⟩
    exact .step ψ ho (hh.symm ▸ ih hf)

theorem Series.quotient [B.Normal] (h : Series (⊤ : Subgroup G) B) :
    Series (⊤ : Subgroup (G ⧸ B)) ⊥ := by
  have he := h.map (QuotientGroup.mk' B) (by rw [QuotientGroup.ker_mk'])
  rw [← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective B),
    QuotientGroup.map_mk'_self] at he
  exact he

end Parafree.Fractions.Slice

end

/-!
## Refinement of the common kernel of finitely many integral characters
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


variable {A U : Subgroup G}

theorem one_char (χ : A →* Multiplicative ℤ) : Series A (χ.ker.map A.subtype) := by
  by_cases hn : ∀ a, χ a = 1
  · have hh : χ.ker.map A.subtype = A :=
      le_antisymm (Subgroup.map_subtype_le _) fun a ha => ⟨⟨a,ha⟩,hn _,rfl⟩
    rw [hh]
    exact .nil _
  obtain ⟨φ,⟨s⟩,he⟩ := Coherence.normalize χ hn
  rw [← he]
  exact .step φ s.surjective (.nil _)

theorem refine_chars {ι : Type} (f : ι → U →* Multiplicative ℤ) (S : Finset ι) (h : A ≤ U) :
    ∃ B, Series A B ∧ ∀ x : U, x.val ∈ B ↔ x.val ∈ A ∧ ∀ i ∈ S, f i x = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨A,.nil _,fun x => by simp⟩
  | insert i S _ ih =>
    obtain ⟨B,hb,hm⟩ := ih
    let j := Subgroup.inclusion (hb.le.trans h)
    let χ := (f i).comp j
    refine ⟨_,hb.trans (one_char χ),fun x => ?_⟩
    constructor
    · rintro ⟨b,hb',he⟩
      have ex : x = j b := Subtype.ext he.symm
      subst x
      obtain ⟨ha,hf⟩ := (hm (j b)).mp b.property
      rw [Finset.forall_mem_insert]
      exact ⟨ha,hb',hf⟩
    · rw [Finset.forall_mem_insert]
      rintro ⟨ha,hi,hs⟩
      exact ⟨⟨x.val,(hm x).mpr ⟨ha,hs⟩⟩,hi,rfl⟩

theorem finite_chars {Q : Type} [CommGroup Q] [Group.FG U]
    (h : A ≤ U) (t : U →* Q) (ht : NoFiniteSubgroups Q) :
    ∃ B, Series A B ∧ ∀ x : U, x.val ∈ B ↔ x.val ∈ A ∧ t x = 1 := by
  let _ : Group.FG t.range := Group.fg_of_surjective t.rangeRestrict_surjective
  obtain ⟨d,⟨e⟩⟩ := Adic.Bar.finite_rank (ht.of_injective _ t.range.subtype_injective)
  let f (i : Fin d) : U →* Multiplicative ℤ :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd ((e (t.rangeRestrict a)).toAdd i))
      (fun a b => by rw [map_mul,map_mul];rfl)
  obtain ⟨B,hb,he⟩ := refine_chars f Finset.univ h
  refine ⟨B,hb,fun x => ?_⟩
  simp only [he,Finset.mem_univ,forall_const]
  apply and_congr_right'
  constructor
  · intro hx
    have hh : e (t.rangeRestrict x) = 1 :=
      Multiplicative.toAdd.injective (funext fun i => congrArg Multiplicative.toAdd (hx i))
    exact congrArg Subtype.val (e.injective (hh.trans e.map_one.symm))
  · intro hx i
    have hh : t.rangeRestrict x = 1 := Subtype.ext hx
    change Multiplicative.ofAdd ((e (t.rangeRestrict x)).toAdd i) = 1
    rw [hh,map_one];rfl

end Parafree.Fractions.Slice

end

/-!
## The quotient at any stage has a finite series of infinite cyclic factors
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


theorem integer_tf : NoFiniteSubgroups (Multiplicative (ℕ → ℤ)) := by
  intro H h
  apply (Subgroup.eq_bot_iff_forall H).mpr
  intro g hg
  have he : g ^ Nat.card H = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨g,hg⟩ : H)))
  apply Multiplicative.toAdd.injective
  apply nsmul_right_injective (M := ℕ → ℤ) (show Nat.card H ≠ 0 from Nat.card_pos.ne')
  dsimp only
  rw [← toAdd_pow,he,← toAdd_pow,one_pow]

theorem single_layer [Group.FG G] (T : Tower G) (i : ℕ) : Series (T.N i) (T.N (i+1)) := by
  let _ := Subgroup.fg_of_index_ne_zero (T.H i)
  let t : T.H i →* Multiplicative (ℕ → ℤ) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (T.deg i g.val))
      (fun a b => congrArg Multiplicative.ofAdd (T.product i _ a.property _ b.property))
  obtain ⟨B,hb,hm⟩ := finite_chars (T.le i) t integer_tf
  have he : B = T.N (i+1) := by
    ext x
    have ht : T.N (i+1) ≤ T.N i := T.antitone (Nat.le_succ i)
    by_cases hx : x ∈ T.H i
    · change x ∈ B ↔ _
      have hh : x ∈ B ↔ x ∈ T.N i ∧ T.deg i x = 0 := hm ⟨x,hx⟩
      rw [hh,T.ker _ _ hx,and_iff_right_of_imp (fun h => ht h)]
    exact iff_of_false (fun h => hx (T.le i (hb.le h))) (fun h => hx (T.le i (ht h)))
  exact he ▸ hb

theorem to_stage [Group.FG G] (T : Tower G) (i : ℕ) : Series ⊤ (T.N i) := by
  induction i with
  | zero => rw [T.start];exact .nil _
  | succ i ih => exact ih.trans (single_layer T i)

/-- The three conditions on the descended character and the auxiliary normal subgroup. -/
theorem stage_data [Group.FG G] :
    Function.Surjective L.W.char ∧ T.N m ≤ L.W.char.ker.map (T.H m).subtype ∧
      Series (⊤ : Subgroup (G ⧸ T.N m)) ⊥ :=
  ⟨L.W.surjective L.onto,by rw [L.ker_map];exact L.W.le_kernel,(to_stage T m).quotient⟩

end Parafree.Fractions.Slice

end
