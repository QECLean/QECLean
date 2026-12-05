module

public import QEC.Stabilizer.Framework.ColorSurface.Restriction

/-!
# Midpoint subdivision of a colored triangulation

Cutting every triangle of a 3-colored triangulation `T` into four along the
midpoints of its sides gives a 3-colored triangulation `T'`: the midpoint of a
side takes the color of the opposite vertex. A triangle `q` of `T` becomes
three *corner* triangles `(q, some i)`, at its vertices of color `i`, and a
*center* triangle `(q, none)`. The semi-hyperbolic color codes are the color
codes of one or two subdivisions of a triangle-group tiling.

`Subdivision T T'` records that `T'` is the subdivision of `T`, and the
statements here carry certificates for `T` over to `T'`:

* `Subdivision.detects`: signatures that detect the homology of the
  restricted lattice of a color in `T` do so in `T'`, with the signature of a
  side of `T` moved to the side between a center and its corner of that color;
* `Subdivision.noPar`: the restricted lattice of `T'` has no parallel edges;
* `Subdivision.gemConnected`, `Subdivision.vtxSurjective`: `T'` is connected,
  and every vertex of `T'` is a vertex of a triangle, if this holds for `T`.

The first one rests on the projection `proj c`, which sends a chain `x'` of
`T'` to the chain `q ↦ x' (q, none) + x' (q, some c)` of `T`. It maps the
restricted cycles of the color `c` to restricted cycles, and a restricted
cycle of `T'` whose projection is a restricted boundary is one itself.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators

namespace ColorTriangulation

/-- Three distinct colors are all the colors. -/
lemma sum_three {M : Type*} [AddCommMonoid M] {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : Fin 3 → M) : ∑ j, f j = f a + f b + f c := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    revert a b c
    decide
  rw [huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

/-- The color other than two distinct colors and different from both. -/
lemma eq_third {a b c i : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) (hia : i ≠ a)
    (hib : i ≠ b) : i = c := by
  have h1 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h2 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h3 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h4 : i.val ≠ a.val := fun h => hia (Fin.ext h)
  have h5 : i.val ≠ b.val := fun h => hib (Fin.ext h)
  have := a.2
  have := b.2
  have := c.2
  have := i.2
  exact Fin.ext (by omega)

/-- Arithmetic in characteristic two. -/
lemma zmod2_swap {a b c d : ZMod 2} (h : a + b = c + d) : b + c = a + d := by
  revert a b c d
  decide

lemma zmod2_swap' {a b c d : ZMod 2} (h : a + b = c + d) : a + d = b + c := by
  revert a b c d
  decide

lemma zmod2_cancel {f a x b y : ZMod 2} (h : f + a + x = f + b + y) : x + a = y + b := by
  revert f a x b y
  decide

variable (T : ColorTriangulation)

/-- The signatures `ω`, one natural number for each triangle, read as the
signature of its side of color `c`, **detect** the homology of the restricted
lattice of `c`: a restricted cycle on which every bit of the signature sums to
zero is a restricted boundary. -/
def Detects (c : Fin 3) (ω : T.Q → ℕ) : Prop :=
  ∀ x ∈ T.resCycles c,
    (∀ i : ℕ, ∑ q, x q * (if (ω q).testBit i then 1 else 0 : ZMod 2) = 0) →
    x ∈ T.resBoundaries c

/-- The restricted lattice of the color `c` has no parallel edges: two
triangles with the same vertices of the other two colors share their side of
color `c`. -/
def NoPar (c : Fin 3) : Prop :=
  ∀ a b : Fin 3, a ≠ c → b ≠ c → a ≠ b → ∀ p q : T.Q,
    T.vtx a p = T.vtx a q → T.vtx b p = T.vtx b q → p = q ∨ p = T.nb c q

/-- No vertex of color `c` lies on two triangles only. -/
def NoDigon (c : Fin 3) : Prop :=
  ∀ a b : Fin 3, a ≠ c → b ≠ c → a ≠ b → ∀ q : T.Q, T.nb a q ≠ T.nb b q

/-- Any two triangles are joined by a chain of adjacent triangles. -/
def GemConnected : Prop :=
  ∀ p q : T.Q, Relation.ReflTransGen (fun x y => ∃ c, y = T.nb c x) p q

/-- Every vertex is a vertex of some triangle. -/
def VtxSurjective : Prop := ∀ v : T.V, ∃ c q, T.vtx c q = v

/-- `T'` is the midpoint subdivision of `T`. -/
structure Subdivision (T T' : ColorTriangulation) where
  /-- The four triangles in a triangle of `T`: the corner at its vertex of
  color `i` is `(q, some i)`, and the center is `(q, none)`. -/
  tri : T.Q × Option (Fin 3) ≃ T'.Q
  /-- A vertex of `T`, as a vertex of `T'`. -/
  old : T.V → T'.V
  /-- The midpoint of the side of color `x` of a triangle. -/
  mid : Fin 3 → T.Q → T'.V
  nb_center : ∀ (x : Fin 3) (q : T.Q), T'.nb x (tri (q, none)) = tri (q, some x)
  nb_corner : ∀ (x y i : Fin 3) (q : T.Q), x ≠ y → x ≠ i → y ≠ i →
    T'.nb x (tri (q, some i)) = tri (T.nb y q, some i)
  vtx_corner : ∀ (x : Fin 3) (q : T.Q), T'.vtx x (tri (q, some x)) = old (T.vtx x q)
  vtx_other : ∀ (x : Fin 3) (q : T.Q) (o : Option (Fin 3)), o ≠ some x →
    T'.vtx x (tri (q, o)) = mid x q
  old_injective : Function.Injective old
  old_ne_mid : ∀ (v : T.V) (x : Fin 3) (q : T.Q), old v ≠ mid x q
  mid_eq_iff : ∀ (x : Fin 3) (p q : T.Q), mid x p = mid x q ↔ p = q ∨ p = T.nb x q

namespace Subdivision

variable {T} {T' : ColorTriangulation} (S : Subdivision T T')

theorem mid_ne_old (x : Fin 3) (q : T.Q) (v : T.V) : S.mid x q ≠ S.old v :=
  fun h => S.old_ne_mid v x q h.symm

theorem nb_corner_self (x : Fin 3) (q : T.Q) :
    T'.nb x (S.tri (q, some x)) = S.tri (q, none) := by
  rw [← S.nb_center x q, T'.nb_nb]

/-- A sum over the triangles of the subdivision, triangle by triangle. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (F : T'.Q → M) :
    ∑ q', F q' = ∑ q, (F (S.tri (q, none)) + ∑ j : Fin 3, F (S.tri (q, some j))) := by
  rw [← S.tri.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun q _ => Fintype.sum_option _

/-- The projection of a chain of the subdivision: the center of a triangle
plus its corner of color `c`. -/
def proj (c : Fin 3) (x' : T'.Q → ZMod 2) (q : T.Q) : ZMod 2 :=
  x' (S.tri (q, none)) + x' (S.tri (q, some c))

/-- The signatures of the subdivision: the side of color `c` between a center
and its corner of color `c` has the signature of the side of color `c` of the
triangle, and the other sides of color `c` have signature zero. -/
def liftSig (c : Fin 3) (ω : T.Q → ℕ) (q' : T'.Q) : ℕ :=
  match (S.tri.symm q').2 with
  | none => ω (S.tri.symm q').1
  | some j => if j = c then ω (S.tri.symm q').1 else 0

@[simp] theorem liftSig_center (c : Fin 3) (ω : T.Q → ℕ) (q : T.Q) :
    S.liftSig c ω (S.tri (q, none)) = ω q := by
  simp [liftSig]

@[simp] theorem liftSig_corner (c : Fin 3) (ω : T.Q → ℕ) (q : T.Q) (j : Fin 3) :
    S.liftSig c ω (S.tri (q, some j)) = if j = c then ω q else 0 := by
  simp [liftSig]

/-- The triangles of a subdivided triangle away from its corner of color `a`. -/
def rest (a : Fin 3) (x' : T'.Q → ZMod 2) (q : T.Q) : ZMod 2 :=
  x' (S.tri (q, none)) + ∑ j : Fin 3, if j = a then 0 else x' (S.tri (q, some j))

theorem rest_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x' : T'.Q → ZMod 2) (q : T.Q) :
    S.rest b x' q = S.proj c x' q + x' (S.tri (q, some a)) := by
  rw [rest, proj, sum_three hab hac hbc, ite_eq_right hab, ite_eq_left rfl, ite_eq_right hbc.symm]
  abel

/-- The syndrome of a chain of the subdivision at a vertex of `T`. -/
theorem push_old (a : Fin 3) (x' : T'.Q → ZMod 2) (v : T.V) :
    T'.push a x' (S.old v) = ∑ q, if T.vtx a q = v then x' (S.tri (q, some a)) else 0 := by
  rw [push_apply, S.sum_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h0 : (none : Option (Fin 3)) ≠ some a := by simp
  have hside : ∀ j ∈ Finset.univ, j ≠ a →
      (if T'.vtx a (S.tri (q, some j)) = S.old v then x' (S.tri (q, some j)) else 0) = 0 := by
    intro j _ hj
    have hj' : (some j : Option (Fin 3)) ≠ some a := fun h => hj (Option.some.inj h)
    rw [S.vtx_other a q (some j) hj', ite_eq_right (S.mid_ne_old _ _ _)]
  rw [S.vtx_other a q none h0, ite_eq_right (S.mid_ne_old _ _ _), zero_add,
    Finset.sum_eq_single a hside (fun h => absurd (Finset.mem_univ _) h), S.vtx_corner]
  by_cases h : T.vtx a q = v
  · rw [ite_eq_left h, ite_eq_left (congrArg S.old h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (S.old_injective h')]

/-- The syndrome of a chain of the subdivision at the midpoint of a side. -/
theorem push_mid (a : Fin 3) (x' : T'.Q → ZMod 2) (q : T.Q) :
    T'.push a x' (S.mid a q) = S.rest a x' q + S.rest a x' (T.nb a q) := by
  rw [push_apply, S.sum_eq]
  have hterm : ∀ p : T.Q,
      ((if T'.vtx a (S.tri (p, none)) = S.mid a q then x' (S.tri (p, none)) else 0) +
        ∑ j : Fin 3, if T'.vtx a (S.tri (p, some j)) = S.mid a q
          then x' (S.tri (p, some j)) else 0) =
      (if p = q then S.rest a x' p else 0) + (if p = T.nb a q then S.rest a x' p else 0) := by
    intro p
    have hsum : (∑ j : Fin 3, if T'.vtx a (S.tri (p, some j)) = S.mid a q
        then x' (S.tri (p, some j)) else 0) =
        ∑ j : Fin 3, if S.mid a p = S.mid a q
          then (if j = a then 0 else x' (S.tri (p, some j))) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = a
      · rw [hj, S.vtx_corner, ite_eq_right (S.old_ne_mid _ _ _), ite_eq_left rfl, ite_self]
      · have hj' : (some j : Option (Fin 3)) ≠ some a := fun h => hj (Option.some.inj h)
        rw [S.vtx_other a p (some j) hj', ite_eq_right hj]
    have h0 : (none : Option (Fin 3)) ≠ some a := by simp
    rw [hsum, S.vtx_other a p none h0]
    by_cases h : S.mid a p = S.mid a q
    · simp only [ite_eq_left h]
      rcases (S.mid_eq_iff a p q).1 h with hp | hp
      · have hp' : ¬ p = T.nb a q := fun h' => T.nb_ne a q (h'.symm.trans hp)
        rw [ite_eq_left hp, ite_eq_right hp', add_zero, rest]
      · have hp' : ¬ p = q := fun h' => T.nb_ne a q (hp.symm.trans h')
        rw [ite_eq_right hp', ite_eq_left hp, zero_add, rest]
    · have h1 : ¬ p = q := fun h' => h ((S.mid_eq_iff a p q).2 (Or.inl h'))
      have h2 : ¬ p = T.nb a q := fun h' => h ((S.mid_eq_iff a p q).2 (Or.inr h'))
      simp only [ite_eq_right h, Finset.sum_const_zero, add_zero]
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]

/-- Around the midpoint of a side of a color other than `c`, a restricted
cycle of the subdivision has an even number of triangles. -/
theorem rest_nb {c b : Fin 3} (hbc : b ≠ c) {x' : T'.Q → ZMod 2} (hx : x' ∈ T'.resCycles c)
    (q : T.Q) : S.rest b x' (T.nb b q) = S.rest b x' q := by
  have h := congrFun (mem_resCycles_iff.1 hx b hbc) (S.mid b q)
  rw [S.push_mid, Pi.zero_apply] at h
  exact (CharTwo.add_eq_zero.1 h).symm

/-- The projection of a restricted cycle is a restricted cycle. -/
theorem proj_mem_resCycles (c : Fin 3) {x' : T'.Q → ZMod 2} (hx : x' ∈ T'.resCycles c) :
    S.proj c x' ∈ T.resCycles c := by
  rw [mem_resCycles_iff]
  intro a hac
  obtain ⟨b, hba, hbc⟩ := exists_ne_ne a c
  funext v
  rw [push_apply, Pi.zero_apply]
  have h1 : ∀ q, S.proj c x' q = S.rest b x' q + x' (S.tri (q, some a)) := fun q => by
    rw [S.rest_eq hba.symm hac hbc x' q, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h2 : (∑ q, if T.vtx a q = v then x' (S.tri (q, some a)) else 0) = 0 := by
    rw [← S.push_old, mem_resCycles_iff.1 hx a hac, Pi.zero_apply]
  have h3 : (∑ q, if T.vtx a q = v then S.rest b x' q else 0) = 0 :=
    T.sum_eq_zero_of_nb_invariant b _ fun q => by
      simp only [T.vtx_nb a b hba.symm q, S.rest_nb hbc hx q]
  have h4 : ∀ q, (if T.vtx a q = v then S.proj c x' q else 0) =
      (if T.vtx a q = v then S.rest b x' q else 0) +
        (if T.vtx a q = v then x' (S.tri (q, some a)) else 0) := fun q => by
    by_cases h : T.vtx a q = v
    · simp only [ite_eq_left h, h1]
    · simp only [ite_eq_right h, add_zero]
  rw [Finset.sum_congr rfl fun q _ => h4 q, Finset.sum_add_distrib, h3, h2, add_zero]

/-- The signatures of the subdivision on a chain are the signatures of `T` on
its projection. -/
theorem sum_liftSig (c : Fin 3) (ω : T.Q → ℕ) (x' : T'.Q → ZMod 2) (i : ℕ) :
    ∑ q', x' q' * (if (S.liftSig c ω q').testBit i then 1 else 0 : ZMod 2) =
      ∑ q, S.proj c x' q * (if (ω q).testBit i then 1 else 0 : ZMod 2) := by
  rw [S.sum_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hside : ∀ j ∈ Finset.univ, j ≠ c → x' (S.tri (q, some j)) *
      (if (S.liftSig c ω (S.tri (q, some j))).testBit i then 1 else 0 : ZMod 2) = 0 := by
    intro j _ hj
    rw [S.liftSig_corner, ite_eq_right hj, Nat.zero_testBit]
    simp
  rw [Finset.sum_eq_single c hside (fun h => absurd (Finset.mem_univ _) h),
    S.liftSig_center, S.liftSig_corner, ite_eq_left rfl, proj, add_mul]

/-- A restricted cycle of the subdivision whose projection is a restricted
boundary is a restricted boundary. -/
theorem mem_resBoundaries_of_proj (c : Fin 3) {x' : T'.Q → ZMod 2}
    (hx : x' ∈ T'.resCycles c) (hp : S.proj c x' ∈ T.resBoundaries c) :
    x' ∈ T'.resBoundaries c := by
  obtain ⟨f, hf, s, hs, hfs⟩ := Submodule.mem_sup.1 hp
  rw [mem_chk_iff] at hf
  rw [mem_sym_iff] at hs
  -- the potential on the subdivision
  let f' : T'.Q → ZMod 2 := fun q' => match (S.tri.symm q').2 with
    | none => s (S.tri.symm q').1
    | some j => if j = c then f (S.tri.symm q').1 else s (S.tri.symm q').1
  have hf'n : ∀ q, f' (S.tri (q, none)) = s q := fun q => by simp [f']
  have hf'c : ∀ q, f' (S.tri (q, some c)) = f q := fun q => by simp [f']
  have hf'o : ∀ q (j : Fin 3), j ≠ c → f' (S.tri (q, some j)) = s q := fun q j hj => by
    simp [f', hj]
  have hf'o' : ∀ q (o : Option (Fin 3)), o ≠ some c → f' (S.tri (q, o)) = s q := by
    intro q o ho
    cases o with
    | none => exact hf'n q
    | some j => exact hf'o q j fun h => ho (congrArg some h)
  have hsum : ∀ q, x' (S.tri (q, none)) + x' (S.tri (q, some c)) = f q + s q := fun q =>
    (congrFun hfs q).symm
  have hchk : f' ∈ T'.chk c := by
    rw [mem_chk_iff]
    intro q' p' hv
    obtain ⟨⟨q, o⟩, rfl⟩ := S.tri.surjective q'
    obtain ⟨⟨p, o'⟩, rfl⟩ := S.tri.surjective p'
    by_cases ho : o = some c
    · by_cases ho' : o' = some c
      · subst ho ho'
        rw [S.vtx_corner, S.vtx_corner] at hv
        rw [hf'c, hf'c]
        exact hf q p (S.old_injective hv)
      · subst ho
        rw [S.vtx_corner, S.vtx_other c p o' ho'] at hv
        exact absurd hv (S.old_ne_mid _ _ _)
    · by_cases ho' : o' = some c
      · subst ho'
        rw [S.vtx_other c q o ho, S.vtx_corner] at hv
        exact absurd hv.symm (S.old_ne_mid _ _ _)
      · rw [S.vtx_other c q o ho, S.vtx_other c p o' ho'] at hv
        rw [hf'o' q o ho, hf'o' p o' ho']
        rcases (S.mid_eq_iff c q p).1 hv with h | h
        · rw [h]
        · rw [h, hs]
  have hsym : x' + f' ∈ T'.sym c := by
    rw [mem_sym_iff]
    intro q'
    obtain ⟨⟨q, o⟩, rfl⟩ := S.tri.surjective q'
    simp only [Pi.add_apply]
    cases o with
    | none =>
      rw [S.nb_center, hf'n, hf'c]
      exact zmod2_swap (hsum q)
    | some a =>
      by_cases hac : a = c
      · subst hac
        rw [S.nb_corner_self, hf'n, hf'c]
        exact zmod2_swap' (hsum q)
      · obtain ⟨b, hba, hbc⟩ := exists_ne_ne a c
        rw [S.nb_corner c b a q hbc.symm (Ne.symm hac) hba, hf'o _ a hac, hf'o _ a hac]
        have hr := S.rest_nb hbc hx q
        rw [S.rest_eq hba.symm hac hbc, S.rest_eq hba.symm hac hbc, proj, proj, hsum, hsum,
          hf (T.nb b q) q (T.vtx_nb c b hbc.symm q)] at hr
        exact zmod2_cancel hr
  have hx' : x' = f' + (x' + f') := by
    funext q'
    simp only [Pi.add_apply]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [hx']
  exact Submodule.add_mem_sup hchk hsym

/-- **Signatures that detect the homology of the restricted lattice of a color
in a triangulation do so in its subdivision.** -/
theorem detects {c : Fin 3} {ω : T.Q → ℕ} (h : T.Detects c ω) :
    T'.Detects c (S.liftSig c ω) := fun x' hx hsig =>
  S.mem_resBoundaries_of_proj c hx
    (h _ (S.proj_mem_resCycles c hx) fun i => by rw [← S.sum_liftSig]; exact hsig i)

include S in
/-- The subdivision has no vertex on two triangles only. -/
theorem noDigon {c : Fin 3} (h : T.NoDigon c) : T'.NoDigon c := by
  intro a b hac hbc hab q'
  obtain ⟨⟨q, o⟩, rfl⟩ := S.tri.surjective q'
  cases o with
  | none =>
    rw [S.nb_center, S.nb_center]
    exact fun h' => hab (Option.some.inj (Prod.mk.inj (S.tri.injective h')).2)
  | some i =>
    by_cases hia : i = a
    · subst hia
      rw [S.nb_corner_self, S.nb_corner b c i q hbc hab.symm hac.symm]
      exact fun h' => by cases (Prod.mk.inj (S.tri.injective h')).2
    · by_cases hib : i = b
      · subst hib
        rw [S.nb_corner_self, S.nb_corner a c i q hac hab hbc.symm]
        exact fun h' => by cases (Prod.mk.inj (S.tri.injective h')).2
      · have hic : i = c := eq_third hac hbc hab hia hib
        subst hic
        rw [S.nb_corner a b i q hab hac hbc, S.nb_corner b a i q hab.symm hbc hac]
        exact fun h' => h a b hac hbc hab q (Prod.mk.inj (S.tri.injective h')).1.symm

include S in
/-- **The restricted lattice of a subdivision has no parallel edges.** -/
theorem noPar {c : Fin 3} (h : T.NoDigon c) : T'.NoPar c := by
  intro a b hac hbc hab p' q' hva hvb
  obtain ⟨⟨p, o⟩, rfl⟩ := S.tri.surjective p'
  obtain ⟨⟨q, o'⟩, rfl⟩ := S.tri.surjective q'
  by_cases hoa : o = some a
  · -- an edge from a vertex of `T` of color `a`
    subst hoa
    have hob : (some a : Option (Fin 3)) ≠ some b := fun h => hab (Option.some.inj h)
    by_cases ho'a : o' = some a
    · subst ho'a
      rw [S.vtx_other b p _ hob, S.vtx_other b q _ hob] at hvb
      rcases (S.mid_eq_iff b p q).1 hvb with hpq | hpq
      · exact Or.inl (by rw [hpq])
      · exact Or.inr (by rw [S.nb_corner c b a q hbc.symm hac.symm hab.symm, hpq])
    · rw [S.vtx_corner, S.vtx_other a q o' ho'a] at hva
      exact absurd hva (S.old_ne_mid _ _ _)
  · by_cases ho'a : o' = some a
    · subst ho'a
      rw [S.vtx_other a p o hoa, S.vtx_corner] at hva
      exact absurd hva.symm (S.old_ne_mid _ _ _)
    · rw [S.vtx_other a p o hoa, S.vtx_other a q o' ho'a] at hva
      by_cases hob : o = some b
      · subst hob
        by_cases ho'b : o' = some b
        · subst ho'b
          rcases (S.mid_eq_iff a p q).1 hva with hpq | hpq
          · exact Or.inl (by rw [hpq])
          · exact Or.inr (by rw [S.nb_corner c a b q hac.symm hbc.symm hab, hpq])
        · rw [S.vtx_corner, S.vtx_other b q o' ho'b] at hvb
          exact absurd hvb (S.old_ne_mid _ _ _)
      · by_cases ho'b : o' = some b
        · subst ho'b
          rw [S.vtx_other b p o hob, S.vtx_corner] at hvb
          exact absurd hvb.symm (S.old_ne_mid _ _ _)
        · -- an edge between two midpoints, inside a triangle of `T`
          rw [S.vtx_other b p o hob, S.vtx_other b q o' ho'b] at hvb
          have hpq : p = q := by
            rcases (S.mid_eq_iff a p q).1 hva with h1 | h1
            · exact h1
            · rcases (S.mid_eq_iff b p q).1 hvb with h2 | h2
              · exact h2
              · exact absurd (h1.symm.trans h2) (h a b hac hbc hab q)
          subst hpq
          have hcase : ∀ o : Option (Fin 3), o ≠ some a → o ≠ some b → o = none ∨ o = some c := by
            intro o h1 h2
            cases o with
            | none => exact Or.inl rfl
            | some i =>
              refine Or.inr (congrArg some ?_)
              exact eq_third hac hbc hab (fun h => h1 (congrArg some h))
                (fun h => h2 (congrArg some h))
          rcases hcase o hoa hob with rfl | rfl <;> rcases hcase o' ho'a ho'b with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (S.nb_corner_self c p).symm
          · exact Or.inr (S.nb_center c p).symm
          · exact Or.inl rfl

include S in
/-- The subdivision of a connected triangulation is connected. -/
theorem gemConnected (h : T.GemConnected) : T'.GemConnected := by
  -- within a triangle of `T`
  have hin : ∀ (q : T.Q) (o : Option (Fin 3)),
      Relation.ReflTransGen (fun x y => ∃ c, y = T'.nb c x) (S.tri (q, o)) (S.tri (q, none)) := by
    intro q o
    cases o with
    | none => exact Relation.ReflTransGen.refl
    | some i => exact Relation.ReflTransGen.single ⟨i, (S.nb_corner_self i q).symm⟩
  have hin' : ∀ (q : T.Q) (o : Option (Fin 3)),
      Relation.ReflTransGen (fun x y => ∃ c, y = T'.nb c x) (S.tri (q, none)) (S.tri (q, o)) := by
    intro q o
    cases o with
    | none => exact Relation.ReflTransGen.refl
    | some i => exact Relation.ReflTransGen.single ⟨i, (S.nb_center i q).symm⟩
  -- across a side of `T`
  have hstep : ∀ p q : T.Q, Relation.ReflTransGen (fun x y => ∃ c, y = T.nb c x) p q →
      Relation.ReflTransGen (fun x y => ∃ c, y = T'.nb c x) (S.tri (p, none))
        (S.tri (q, none)) := by
    intro p q hpq
    induction hpq with
    | refl => exact Relation.ReflTransGen.refl
    | @tail r _ _ hs ih =>
      obtain ⟨y, rfl⟩ := hs
      obtain ⟨i, hiy, -⟩ := exists_ne_ne y y
      obtain ⟨x, hxy, hxi⟩ := exists_ne_ne y i
      refine ih.trans ((hin' r (some i)).trans (Relation.ReflTransGen.head
        ⟨x, (S.nb_corner x y i r hxy hxi hiy.symm).symm⟩ (hin (T.nb y r) (some i))))
  intro p' q'
  obtain ⟨⟨p, o⟩, rfl⟩ := S.tri.surjective p'
  obtain ⟨⟨q, o'⟩, rfl⟩ := S.tri.surjective q'
  exact (hin p o).trans ((hstep p q (h p q)).trans (hin' q o'))

/-- Every vertex of the subdivision is a vertex of a triangle, if every vertex
of `T'` is a vertex of `T` or a midpoint. -/
theorem vtxSurjective (h : T.VtxSurjective)
    (hcover : ∀ v' : T'.V, (∃ v, v' = S.old v) ∨ ∃ x q, v' = S.mid x q) :
    T'.VtxSurjective := by
  intro v'
  rcases hcover v' with ⟨v, rfl⟩ | ⟨x, q, rfl⟩
  · obtain ⟨c, q, rfl⟩ := h v
    exact ⟨c, S.tri (q, some c), S.vtx_corner c q⟩
  · exact ⟨x, S.tri (q, none), S.vtx_other x q none (fun h => by cases h)⟩

end Subdivision

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
