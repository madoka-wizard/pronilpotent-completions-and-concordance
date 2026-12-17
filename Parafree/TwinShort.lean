module

public import Parafree.TwinScale
public import Parafree.TwinFar
import Lean.Elab.Tactic.Omega

/-!
# Convexity of an associated free factor in its own coordinates
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


theorem j_iff (s : Bool) (x : T.P.B) : x ∈ T.J s ↔ (T.coord s).symm x ∈ T.P.A := by
  constructor
  · rintro ⟨a,rfl⟩
    change (T.coord s).symm (T.coord s a.val) ∈ T.P.A
    rw [MulEquiv.symm_apply_apply]
    exact a.property
  intro h
  exact ⟨⟨_,h⟩,MulEquiv.apply_symm_apply _ _⟩

theorem j_inj (s : Bool) : Function.Injective (T.j s) :=
  (T.coord s).injective.comp T.P.A.subtype_injective

theorem j_pure (h : x⁻¹*y ∈ T.J s) : T.P.pureA (T.route s x y) :=
  T.P.pure_word ⟨_,(T.j_iff _ _).mp h⟩

theorem j_convex (h : x⁻¹*y ∈ T.J s) (he : T.Bet s x p y) : x⁻¹*p ∈ T.J s := by
  have ht := T.j_pure h
  rw [he.concat] at ht
  have h₁ := T.P.read_pure (T.P.pure_sub ht (List.sublist_append_left _ _))
  rw [T.j_iff,← T.walk_route s x p,T.walk_base,MulEquiv.symm_apply_apply]
  exact h₁

theorem tube_self (D : Set T.P.B) (s : Bool) (ha : a ∈ D) :
    T.Tube D s a := ⟨1,Subgroup.one_mem _,a,ha,one_mul _⟩

theorem tube_inv {D : Set T.P.B} (ha : a ∈ T.J s) (hx : T.Tube D s (a⁻¹*x)) :
    T.Tube D s x := by
  obtain ⟨b,hb,d,hd,he⟩ := hx
  exact ⟨_,(T.J s).mul_mem ha hb,d,hd,by rw [mul_assoc,he,mul_inv_cancel_left]⟩

theorem relative_j (h : x⁻¹*y ∈ T.J s) (a : T.P.B) :
    (a*x)⁻¹*(a*y) ∈ T.J s := by
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact h

end Parafree.Coherence.Twin

end

/-!
## Comparison of geodesics for the two bases
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


variable {T}

theorem Scale.along (h : T.Scale k) (t : Bool) (hp : T.Bet s x p y) :
    ∃ z, T.Bet t x z y ∧ T.dist s p z ≤ k := by
  induction n : T.dist t x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : T.dist t x y = 0
    · have he := T.dist_zero hn
      subst y
      have hh := hp.sym.le
      rw [T.dist_self] at hh
      exact ⟨x,T.bet_start _ _ _,by rw [T.dist_symm];omega⟩
    obtain ⟨z,hz,he⟩ := T.choose_point (show 1 ≤ T.dist t x y by omega)
    rcases hp.slim z with h'|h'
    · exact ⟨x,T.bet_start _ _ _,by rw [T.dist_symm];exact h'.le.trans (h.edge _ he)⟩
    have hh := hz.add
    obtain ⟨q,hq,hl⟩ := ih (T.dist t z y) (by omega) h' rfl
    exact ⟨q,hz.last hq,hl⟩

theorem Scale.near (h : T.Scale k) (t : Bool) (hp : T.Bet s x p y) :
    ∃ z, T.Bet t x z y ∧ ∀ u, T.dist u p z ≤ k*k := by
  obtain ⟨z,hz,he⟩ := h.along t hp
  exact ⟨z,hz,fun u => h.ball u he⟩

theorem Bet.trim (h : T.Bet s x p y) (ha : T.dist s x a ≤ n) (hb : T.dist s y b ≤ n) :
    ∃ q, T.Bet s a q b ∧ T.dist s p q ≤ n := by
  rcases h.slim a with h|h
  · have hh := h.add
    exact ⟨a,T.bet_start _ _ _,by omega⟩
  rcases h.slim b with h|h
  · exact ⟨p,h,by simp⟩
  have hh := h.sym.add
  exact ⟨b,T.bet_end _ _ _,by omega⟩

theorem Bet.deep (h : T.Bet s x p y) (ha : T.dist s x a < T.dist s x p)
    (hb : T.dist s y b < T.dist s y p) : T.Bet s a p b := by
  have hh := (h.slim a).resolve_left (fun e => Nat.not_le.mpr ha e.le)
  exact (hh.slim b).resolve_right (fun e => Nat.not_le.mpr hb e.sym.le)

end Parafree.Coherence.Twin

end

/-!
## Subsegments near a coset of an associated free factor
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}

variable {T} {D E : Set T.P.B}


theorem Bend.around (h : T.Bend D s x y)
    (hd : ∀ a ∈ D, T.dist t 1 a ≤ n) :
    ∃ a b, a⁻¹*b ∈ T.J s ∧ T.dist t x a ≤ n ∧ T.dist t y b ≤ n := by
  obtain ⟨p,hp,q,hq,c,hc,rfl⟩ := h
  refine ⟨x*p⁻¹,x*(p⁻¹*c),?_,?_,?_⟩
  · rw [← mul_assoc x,inv_mul_cancel_left]
    exact hc
  · rw [T.dist_symm]
    have hh := (T.dist_move t (x*p⁻¹) 1 p).le.trans (hd p hp)
    rwa [mul_one,inv_mul_cancel_right] at hh
  have hh := (T.dist_move t (x*(p⁻¹*c)) 1 q).le.trans (hd q hq)
  rw [mul_one,mul_assoc x] at hh
  rwa [T.dist_symm]

theorem Scale.along_j (h : T.Scale k) (ha : a⁻¹*b ∈ T.J s)
    (hx : T.dist t x a ≤ n) (hy : T.dist t y b ≤ n)
    (hp : T.Bet t x p y) :
    ∃ r, a⁻¹*r ∈ T.J s ∧ T.dist t r p ≤ n+k*k := by
  obtain ⟨q,hq,he⟩ := hp.trim hx hy
  obtain ⟨r,hr,hd⟩ := h.near s hq
  refine ⟨r,T.j_convex ha hr,?_⟩
  rw [T.dist_symm]
  exact (T.triangle t p q r).trans (Nat.add_le_add he (hd t))

theorem Scale.subbend (h : T.Scale k) (hd : ∀ a ∈ D, T.dist t 1 a ≤ n)
    (he : T.Bend D s x y) (hp : T.Bet t x p y) (hq : T.Bet t x q y) :
    T.Bend (T.ball t 1 (n+k*k)) s p q := by
  obtain ⟨a,b,ha,hx,hy⟩ := he.around hd
  obtain ⟨r,hr,h₁⟩ := h.along_j ha hx hy hp
  obtain ⟨w,hw,h₂⟩ := h.along_j ha hx hy hq
  have hm : r⁻¹*w ∈ T.J s := by
    have hh := (T.J s).mul_mem ((T.J s).inv_mem hr) hw
    rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at hh
  refine ⟨_,(T.ball_delta _ _ _ _).mpr h₁,_,(T.ball_delta _ _ _ _).mpr h₂,_,hm,?_⟩
  simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

end Parafree.Coherence.Twin

end

/-!
## Uniformly bounded intersections with the other family of cosets
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


variable {D : Set T.P.B}

theorem unique_foreign (hx : x ∈ T.J s) (hy : y ∈ T.J s)
    (hu : a*x*b⁻¹ ∈ T.J (!s)) (hv : a*y*b⁻¹ ∈ T.J (!s)) : x = y := by
  apply mul_inv_eq_one.mp
  apply T.separated s _ a ((T.J s).mul_mem hx ((T.J s).inv_mem hy))
  have hh := (T.J (!s)).mul_mem hu ((T.J (!s)).inv_mem hv)
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using hh

theorem finite_foreign (s : Bool) (hd : D.Finite) :
    {x | x ∈ T.J s ∧ T.Bend D (!s) 1 x}.Finite := by
  let A := {x | x ∈ T.J s ∧ T.Bend D (!s) 1 x}
  have hh (x : A) : ∃ a : D × D, a.1.val*x.val*a.2.val⁻¹ ∈ T.J (!s) := by
    obtain ⟨p,hp,q,hq,u,hu,e⟩ := x.property.2
    refine ⟨(⟨p,hp⟩,⟨q,hq⟩),?_⟩
    change p*x.val*q⁻¹ ∈ _
    rw [← e,one_mul,mul_assoc p⁻¹,mul_inv_cancel_left,mul_inv_cancel_right]
    exact hu
  choose f hf using hh
  let _ := hd.to_subtype
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (T.unique_foreign x.property.1 y.property.1 (hf x)
    (by rw [he];exact hf y))

theorem foreign_bound (hd : D.Finite) : ∃ n, ∀ s, ∀ x ∈ T.J s,
    T.Bend D (!s) 1 x → T.dist s 1 x ≤ n := by
  apply Special.Graph.bounded (fun s n => ∀ x ∈ T.J s, T.Bend D (!s) 1 x → T.dist s 1 x ≤ n)
  · intro s i j h e x hx he
    exact (e x hx he).trans h
  intro s
  let _ := (T.finite_foreign s hd).to_subtype
  obtain ⟨n,h⟩ := Special.Graph.uniform
    (fun x : {x | x ∈ T.J s ∧ T.Bend D (!s) 1 x} => T.dist s 1 x.val)
  exact ⟨n,fun x hx he => h ⟨x,hx,he⟩⟩

end Parafree.Coherence.Twin

end

/-!
## Finiteness of the extra commuting displacements
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


variable {T} {D : Set T.P.B}

theorem Scale.single_bound (h : T.Scale k) (hd : D.Finite) :
    ∃ n, ∀ s t x y, x⁻¹*y ∈ T.J s → T.Bend D (!s) x y → T.dist t x y ≤ n := by
  obtain ⟨n,hn⟩ := T.foreign_bound hd
  refine ⟨n*k,?_⟩
  intro s t x y he hb
  have hh := hb.move x⁻¹
  rw [inv_mul_cancel] at hh
  have hu := hn _ _ he hh
  rw [← T.dist_move s x,mul_one,mul_inv_cancel_left] at hu
  exact h.ball _ hu

theorem Scale.double_bound (h : T.Scale k) (hd : D.Finite) :
    ∃ n, ∀ s t x y, x⁻¹*y ∈ T.J s → T.Twice D (!s) x y → T.dist t x y ≤ n := by
  obtain ⟨r,hr⟩ := h.bound_set D hd
  let E := ⋃ s : Bool, T.ball s 1 (r+k*k)
  have he : E.Finite := Set.finite_iUnion (fun s => T.finite_ball s _ _)
  obtain ⟨n,hn⟩ := h.single_bound he
  refine ⟨(n+n)*k,?_⟩
  rintro s t x y hj ⟨z,hx,hy⟩
  obtain ⟨p,hp,hq,hb⟩ := T.median s x z y
  have hi : T.ball s 1 (r+k*k) ⊆ E := Set.subset_iUnion (fun t => T.ball t 1 (r+k*k)) s
  have hu := hn _ s _ _ (T.j_convex hj hb) ((h.subbend (hr s) hx (T.bet_start _ _ _) hp).mono hi)
  have hj' : y⁻¹*x ∈ T.J s := by simpa only [mul_inv_rev,inv_inv] using (T.J s).inv_mem hj
  have hv := hn _ s _ _ (T.j_convex hj' hb.sym)
    ((h.subbend (hr s) hy (T.bet_start _ _ _) hq.sym).mono hi)
  rw [T.dist_symm s y p] at hv
  exact h.ball _ (hb.add.symm ▸ Nat.add_le_add hu hv : T.dist s x y ≤ n+n)

variable (T) in
theorem finite_shortSet (hd : D.Finite) : (T.shortSet D).Finite := by
  obtain ⟨k,hk⟩ := T.scale
  obtain ⟨n,hn⟩ := hk.double_bound hd
  have hf (s : Bool) : ((T.j s) ⁻¹' T.ball s 1 n).Finite :=
    (T.finite_ball _ _ _).preimage (Set.injOn_of_injective (T.j_inj s))
  apply (Set.finite_iUnion hf).subset
  rintro a ⟨s,h⟩
  refine Set.mem_iUnion.mpr ⟨s,?_⟩
  exact hn s s 1 (T.j s a) (by rw [inv_one,one_mul];exact ⟨a,rfl⟩) h

variable (T) in
theorem finite_expand (hd : D.Finite) : (T.expand D).Finite :=
  T.finite_expansion hd (T.finite_shortSet hd)

end Parafree.Coherence.Twin

end
