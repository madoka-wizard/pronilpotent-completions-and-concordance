module

public import Parafree.FiniteLifts
public import Mathlib.GroupTheory.RegularWreathProduct

/-!
# A finite version of the Schreier rank computation

Let U be normal in G and Q = G/U. We use a section s of the projection
with s(1) = 1. Every homomorphism on U induces a homomorphism on G
with values in a regular wreath product. The change of coordinates at
each coset is kept explicitly, so this construction counts all lifts.
-/

@[expose] public section

namespace Parafree.Wreath

universe u v w z

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
  {D : Type w} [Group D] {B : Type z} [Group B]

/-- Apply a homomorphism pointwise on the base of a wreath product. -/
def project (π : D →* B) (Q : Type v) [Group Q] : D ≀ᵣ Q →* B ≀ᵣ Q where
  toFun x := ⟨fun q => π (x.left q), x.right⟩
  map_one' := RegularWreathProduct.ext (by funext q; exact map_one π) rfl
  map_mul' a b := RegularWreathProduct.ext (by funext q; exact map_mul π _ _) rfl

theorem project_surjective {π : D →* B} (hπ : Function.Surjective π) :
    Function.Surjective (project π Q) := by
  intro b
  choose t ht using fun q => hπ (b.left q)
  exact ⟨⟨t, b.right⟩, RegularWreathProduct.ext (funext ht) rfl⟩

theorem card_project_ker (π : D →* B) (Q : Type v) [Group Q] [Finite Q] :
    Nat.card (project π Q).ker = Nat.card π.ker ^ Nat.card Q := by
  let e : (project π Q).ker ≃ (Q → π.ker) :=
    { toFun := fun x q => ⟨x.val.left q, by
        exact congrArg (fun w : B ≀ᵣ Q => w.left q) (MonoidHom.mem_ker.mp x.property)⟩
      invFun := fun t => ⟨⟨fun q => (t q).val, 1⟩, MonoidHom.mem_ker.mpr
        (RegularWreathProduct.ext (funext fun q => MonoidHom.mem_ker.mp (t q).property) rfl)⟩
      left_inv := fun x => Subtype.ext (RegularWreathProduct.ext rfl
        (congrArg RegularWreathProduct.right (MonoidHom.mem_ker.mp x.property)).symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun]

theorem isPGroup [Finite D] [Finite Q] {p : ℕ} [Fact p.Prime]
    (hD : IsPGroup p D) (hQ : IsPGroup p Q) :
    IsPGroup p (D ≀ᵣ Q) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hD
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQ
  apply IsPGroup.of_card (n := a * Nat.card Q + b)
  rw [RegularWreathProduct.card, pow_add, pow_mul, ha, hb]

/-- Choice of coset representatives, normalized at the trivial coset. -/
structure Transversal (U : Subgroup G) [U.Normal] where
  rep : G ⧸ U → G
  proj : ∀ q, QuotientGroup.mk' U (rep q) = q
  one : rep 1 = 1

namespace Transversal

variable {U : Subgroup G} [U.Normal]

noncomputable def choose (U : Subgroup G) [U.Normal] : Transversal U := by
  classical
  let s := Function.surjInv (QuotientGroup.mk'_surjective U)
  refine ⟨fun q => if q = 1 then 1 else s q, ?_, if_pos rfl⟩
  intro q
  split
  · subst q
    exact map_one _
  · exact Function.surjInv_eq _ _

variable (s : Transversal U)

def loop (g : G) (q : G ⧸ U) : U :=
  ⟨(s.rep q)⁻¹ * g * s.rep ((QuotientGroup.mk' U g)⁻¹ * q), by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← QuotientGroup.mk'_apply, map_mul, map_mul, map_inv, s.proj, s.proj]
    simp [mul_assoc]⟩

theorem loop_one (q : G ⧸ U) : s.loop 1 q = 1 := by
  apply Subtype.ext
  simp [loop]

theorem loop_mul (g h : G) (q : G ⧸ U) :
    s.loop (g * h) q = s.loop g q * s.loop h ((QuotientGroup.mk' U g)⁻¹ * q) := by
  apply Subtype.ext
  simp [loop, mul_assoc]

theorem loop_subgroup (u : U) : s.loop u 1 = u := by
  have hu : QuotientGroup.mk' U u = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
  apply Subtype.ext
  simp only [loop, hu, s.one, inv_one, one_mul, mul_one]

theorem loop_rep (q : G ⧸ U) : s.loop (s.rep q) q = 1 := by
  apply Subtype.ext
  simp only [loop, s.proj, inv_mul_cancel, s.one, one_mul, Subgroup.coe_one]

theorem rep_loop (g : G) (q : G ⧸ U) :
    s.rep q * (s.loop g q).val = g * s.rep ((QuotientGroup.mk' U g)⁻¹ * q) := by
  simp [loop, mul_assoc]

/-- The extension of a homomorphism with one change of coordinates per coset. -/
def induce (φ : U →* D) (t : G ⧸ U → D) : G →* D ≀ᵣ (G ⧸ U) where
  toFun g := ⟨fun q => t q * φ (s.loop g q) * (t ((QuotientGroup.mk' U g)⁻¹ * q))⁻¹,
    QuotientGroup.mk' U g⟩
  map_one' := by
    apply RegularWreathProduct.ext _ (map_one _)
    funext q
    simp [loop_one]
  map_mul' g h := by
    apply RegularWreathProduct.ext _ (map_mul _ _ _)
    funext q
    simp [loop_mul, mul_assoc]

@[simp] theorem induce_left (φ : U →* D) (t : G ⧸ U → D) (g : G) (q : G ⧸ U) :
    (s.induce φ t g).left q =
      t q * φ (s.loop g q) * (t ((QuotientGroup.mk' U g)⁻¹ * q))⁻¹ := rfl

@[simp] theorem induce_right (φ : U →* D) (t : G ⧸ U → D) (g : G) :
    (s.induce φ t g).right = QuotientGroup.mk' U g := rfl

end Transversal

end Parafree.Wreath
