module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.CycleSearch

/-!
# Signatures that detect homology: the tree–cotree certificate

A `SurfaceGraph` is a multigraph in which every edge also has two sides, each
a face. The boundary of a set of faces is the set of edges with exactly one
side in it (`faceBd`). A signature `sig : E → ℕ` gives linear functionals
`sigBit sig i` on chains of edges, one per bit.

`TreeCotree` is a certificate that these functionals detect homology: an even
chain on which all of them vanish is a boundary of faces
(`TreeCotree.exists_faceBd_eq`). It consists of

* a *cotree*: a parent edge `par f` for some faces, each separating `f` from a
  face of smaller position;
* a *tree*: a parent edge `up v` for some vertices, each joining `v` to a
  vertex of smaller depth;
* for every edge one of: it is a parent edge of a face; it is a parent edge of
  a vertex and has zero signature; or it owns a bit of the signature that no
  other edge outside the cotree has.

Given a chain, adding faces in order of position clears it on the cotree
edges; the private bits then clear it on the third kind of edges; and what is
left is an even chain supported on a forest, which is zero. No connectivity
or counting hypothesis is needed, and every condition is local, so the
certificate can be checked in time linear in the size of the graph.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators

/-- The functional on chains of edges given by one bit of the signatures. -/
def sigBit {E : Type} [Fintype E] (sig : E → ℕ) (i : ℕ) : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun γ := ∑ e, γ e * if (sig e).testBit i then 1 else 0
  map_add' γ γ' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r γ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem sigBit_apply {E : Type} [Fintype E] (sig : E → ℕ) (i : ℕ) (γ : E → ZMod 2) :
    sigBit sig i γ = ∑ e, γ e * if (sig e).testBit i then 1 else 0 := rfl

/-- On the chain of a walk, the bits of the signature functionals are the bits
of the XOR of the signatures along the walk. -/
theorem sigBit_chainOf {V E : Type} [Fintype E] [DecidableEq E] (sig : E → ℕ) (i : ℕ)
    (p : List (E × V)) :
    sigBit sig i (Multigraph.chainOf p) = if (walkSig sig p).testBit i then 1 else 0 := by
  have hx : ∀ a b : Bool, ((if (a ^^ b) then 1 else 0 : ZMod 2)) =
      (if a then 1 else 0) + if b then 1 else 0 := by decide
  induction p with
  | nil => simp [walkSig]
  | cons st p ih =>
    rw [Multigraph.chainOf_cons, map_add, ih, walkSig, Nat.testBit_xor, hx, sigBit_apply,
      Finset.sum_eq_single st.1 (fun e _ he => by simp [he])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp

/-- If some signature functional is nonzero on the chain of a walk, the XOR of
the signatures along the walk is nonzero. -/
theorem walkSig_ne_zero_of_sigBit {V E : Type} [Fintype E] [DecidableEq E] (sig : E → ℕ)
    {i : ℕ} {p : List (E × V)} (h : sigBit sig i (Multigraph.chainOf p) ≠ 0) :
    walkSig sig p ≠ 0 := fun h0 => h (by rw [sigBit_chainOf, h0]; simp)

/-- A multigraph in which every edge has two sides, each a face. -/
structure SurfaceGraph (V E F : Type) extends Multigraph V E where
  /-- The face on one side of an edge. -/
  faceL : E → F
  /-- The face on the other side of an edge. -/
  faceR : E → F

namespace SurfaceGraph

variable {V E F : Type} (S : SurfaceGraph V E F)

/-- The boundary of a set of faces: the edges with exactly one side in it. -/
def faceBd : (F → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun t e := t (S.faceL e) + t (S.faceR e)
  map_add' t t' := by
    ext e
    simp only [Pi.add_apply]
    ring
  map_smul' r t := by
    ext e
    simp [mul_add]

@[simp] theorem faceBd_apply (t : F → ZMod 2) (e : E) :
    S.faceBd t e = t (S.faceL e) + t (S.faceR e) := rfl

end SurfaceGraph

/-- A tree–cotree certificate for the signature `sig` on a surface graph. -/
structure TreeCotree {V E F : Type} (S : SurfaceGraph V E F) (sig : E → ℕ) where
  /-- The parent edge of a face in the cotree, if any. -/
  par : F → Option E
  /-- The position of a face. -/
  pos : F → ℕ
  /-- The parent edge of `f` has `f` on one side and a face of smaller position
  on the other. -/
  par_spec : ∀ f e, par f = some e →
    (S.faceL e = f ∧ pos (S.faceR e) < pos f) ∨ (S.faceR e = f ∧ pos (S.faceL e) < pos f)
  /-- The parent edge of a vertex in the tree, if any. -/
  up : V → Option E
  /-- The depth of a vertex. -/
  depth : V → ℕ
  /-- The parent edge of `v` joins `v` to a vertex of smaller depth. -/
  up_spec : ∀ v e, up v = some e →
    (S.left e = v ∧ depth (S.right e) < depth v) ∨ (S.right e = v ∧ depth (S.left e) < depth v)
  /-- Every edge is a cotree edge, a tree edge with zero signature, or owns a
  bit that no other edge outside the cotree has. -/
  kind : ∀ e, (∃ f, par f = some e) ∨ ((∃ v, up v = some e) ∧ sig e = 0) ∨
    ∃ i, ∀ e', (∀ f, par f ≠ some e') → ((sig e').testBit i = true ↔ e' = e)

namespace TreeCotree

variable {V E F : Type} {S : SurfaceGraph V E F} {sig : E → ℕ}

/-- Adding faces in order of position clears a chain on the cotree edges of
all faces of position below `k`. -/
theorem exists_clear (C : TreeCotree S sig) (γ : E → ZMod 2) (k : ℕ) :
    ∃ t : F → ZMod 2, ∀ f e, C.pos f < k → C.par f = some e → (γ + S.faceBd t) e = 0 := by
  classical
  have hu : ∀ u : ZMod 2, u + (if u ≠ 0 then 1 else 0) = 0 := by decide
  induction k with
  | zero => exact ⟨0, fun f e h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    let ind : F → ZMod 2 := fun f =>
      (C.par f).elim 0 fun e => if C.pos f = k ∧ (γ + S.faceBd t) e ≠ 0 then 1 else 0
    have hind0 : ∀ g, C.pos g ≠ k → ind g = 0 := fun g hg => by
      change (C.par g).elim 0 (fun e => if C.pos g = k ∧ (γ + S.faceBd t) e ≠ 0 then 1 else 0) =
        (0 : ZMod 2)
      cases C.par g with
      | none => rfl
      | some e => exact ite_eq_right fun h => hg h.1
    have hind1 : ∀ f e, C.par f = some e →
        ind f = if C.pos f = k ∧ (γ + S.faceBd t) e ≠ 0 then 1 else 0 := fun f e hfe => by
      change (C.par f).elim 0 (fun e => if C.pos f = k ∧ (γ + S.faceBd t) e ≠ 0 then 1 else 0) =
        (if C.pos f = k ∧ (γ + S.faceBd t) e ≠ 0 then 1 else 0 : ZMod 2)
      rw [hfe]
      rfl
    refine ⟨t + ind, fun f e hf hfe => ?_⟩
    have hval : (γ + S.faceBd (t + ind)) e = (γ + S.faceBd t) e + ind f := by
      have hother : ∀ g, C.pos g < C.pos f → ind g = 0 := fun g hg => hind0 g (by omega)
      rcases C.par_spec f e hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Pi.add_apply, map_add, SurfaceGraph.faceBd_apply, h1, hother _ h2]
        ring
      · simp only [Pi.add_apply, map_add, SurfaceGraph.faceBd_apply, h1, hother _ h2]
        ring
    rw [hval, hind1 f e hfe]
    by_cases hk : C.pos f = k
    · simp only [hk, true_and]
      exact hu _
    · rw [ite_eq_right fun h => hk h.1, add_zero]
      exact ht f e (by omega) hfe

/-- An even chain that vanishes on the cotree edges and on which every
signature functional vanishes is zero. -/
theorem eq_zero_of_clear [Finite V] [DecidableEq V] [Fintype E] (C : TreeCotree S sig)
    {γ : E → ZMod 2} (hbd : S.bd γ = 0) (hsig : ∀ i, sigBit sig i γ = 0)
    (hco : ∀ f e, C.par f = some e → γ e = 0) : γ = 0 := by
  classical
  cases nonempty_fintype V
  -- the edges that own a bit
  have hlo : ∀ e i, (∀ e', (∀ f, C.par f ≠ some e') → ((sig e').testBit i = true ↔ e' = e)) →
      γ e = 0 := by
    intro e i hi
    by_cases hce : ∃ f, C.par f = some e
    · obtain ⟨f, hf⟩ := hce
      exact hco f e hf
    · have hbit : (sig e).testBit i = true := (hi e fun f hf => hce ⟨f, hf⟩).2 rfl
      have := hsig i
      rw [sigBit_apply, Finset.sum_eq_single e (fun e' _ he' => ?_)
        (fun h => absurd (Finset.mem_univ _) h), hbit] at this
      · simpa using this
      · by_cases hce' : ∃ f, C.par f = some e'
        · obtain ⟨f, hf⟩ := hce'
          rw [hco f e' hf, zero_mul]
        · have : ¬ (sig e').testBit i = true := fun hb =>
            he' ((hi e' fun f hf => hce' ⟨f, hf⟩).1 hb)
          rw [ite_eq_right this, mul_zero]
  -- the tree edges, from the deepest vertices up
  have htree : ∀ n v e, C.up v = some e → Finset.univ.sup C.depth < C.depth v + n → γ e = 0 := by
    intro n
    induction n with
    | zero =>
      intro v e _ h
      exact absurd (Finset.le_sup (f := C.depth) (Finset.mem_univ v)) (by omega)
    | succ n ih =>
      intro v e hve _
      have hbv := congrFun hbd v
      rw [Multigraph.bd_apply, Finset.sum_eq_single e (fun e' _ he' => ?_)
        (fun h => absurd (Finset.mem_univ _) h)] at hbv
      · rcases C.up_spec v e hve with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 : S.right e ≠ v := fun h => by rw [h] at h2; omega
          simpa [h1, h3] using hbv
        · have h3 : S.left e ≠ v := fun h => by rw [h] at h2; omega
          simpa [h1, h3] using hbv
      · by_contra hne
        have hγ := left_ne_zero_of_mul hne
        have hinc := right_ne_zero_of_mul hne
        have hv : S.left e' = v ∨ S.right e' = v := by
          by_contra hno
          rw [not_or] at hno
          exact hinc (by rw [ite_eq_right hno.1, ite_eq_right hno.2, add_zero])
        rcases C.kind e' with ⟨f, hf⟩ | ⟨⟨v', hv'⟩, -⟩ | ⟨i, hi⟩
        · exact hγ (hco f e' hf)
        · have hdepth : C.depth v' ≤ C.depth v := by
            by_contra hlt
            exact hγ (ih v' e' hv' (by omega))
          have hvv : v = v' := by
            rcases C.up_spec v' e' hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hv with h | h
              · exact h.symm.trans h1
              · rw [h] at h2
                omega
            · rcases hv with h | h
              · rw [h] at h2
                omega
              · exact h.symm.trans h1
          subst hvv
          exact he' (Option.some.inj (hv'.symm.trans hve))
        · exact hγ (hlo e' i hi)
  funext e
  rcases C.kind e with ⟨f, hf⟩ | ⟨⟨v, hv⟩, -⟩ | ⟨i, hi⟩
  · exact hco f e hf
  · exact htree (Finset.univ.sup C.depth + 1) v e hv (by omega)
  · exact hlo e i hi

/-- **The signatures detect homology.** Given a tree–cotree certificate for
signatures that vanish on the boundaries of faces, an even chain on which all
signature functionals vanish is the boundary of a set of faces. -/
theorem exists_faceBd_eq [Finite V] [DecidableEq V] [Fintype E] [Finite F]
    (C : TreeCotree S sig) (hbd2 : ∀ t, S.bd (S.faceBd t) = 0)
    (hsig2 : ∀ i t, sigBit sig i (S.faceBd t) = 0) {γ : E → ZMod 2} (hbd : S.bd γ = 0)
    (hsig : ∀ i, sigBit sig i γ = 0) : ∃ t, γ = S.faceBd t := by
  cases nonempty_fintype F
  obtain ⟨t, ht⟩ := C.exists_clear γ (Finset.univ.sup C.pos + 1)
  refine ⟨t, ?_⟩
  have h0 : γ + S.faceBd t = 0 := C.eq_zero_of_clear
    (by rw [map_add, hbd, hbd2, add_zero])
    (fun i => by rw [map_add, hsig, hsig2, add_zero])
    (fun f e hfe => ht f e (Nat.lt_succ_of_le (Finset.le_sup (f := C.pos) (Finset.mem_univ f))) hfe)
  funext e
  exact CharTwo.add_eq_zero.1 (congrFun h0 e)

end TreeCotree

end Quantum.Stabilizer.ColorSurface
