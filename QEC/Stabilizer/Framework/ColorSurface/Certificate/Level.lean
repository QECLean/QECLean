module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SubdivideLift
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.HomTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTables

/-!
# From a tiling to its subdivisions

A semi-hyperbolic color code of side two or four is the color code of the
triangulation of a tiling subdivided once or twice. Its tables are computed
from those of the tiling (`Tables.subdivide`), and what the certificates need
is checked on the tiling and passed on by theorems. `Tables.Good` collects
it:

* the tables are valid, with automorphisms that move every triangle into the
  base;
* the walk around every vertex closes up (`VertexOK`), after at most `m`
  steps;
* the triangulation is connected (a rank table, `gemConnected_of_rank`);
* no two triangles share two sides (`DigonOK`), so that the restricted
  lattices of a subdivision have no parallel edges.

`Tables.Good.subdivide` is the step to the subdivision,
`Tables.Good.finrank_H1` the number of logical qubits, and
`Tables.Good.graph` the part of a color certificate that depends on the
triangulation only. `Tables.subSig_nb` is the condition `sig_nb` of a color
certificate for the signatures of a subdivision.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace Tables

variable (D : Tables) (S : SideTables)

/-! ## Signatures and degrees of a subdivision -/

theorem subSig_apply (c : ℕ) (ω : ℕ → ℕ) (p j : ℕ) (hj : j < 4) :
    subSig c ω (4 * p + j) = if j = 3 ∨ j = c then ω p else 0 := by
  have h1 : (4 * p + j) % 4 = j := by omega
  have h2 : (4 * p + j) / 4 = p := by omega
  rw [subSig, h1, h2]

/-- The two triangles of an edge of the restricted lattice of a subdivision
have the same signature. -/
theorem subSig_nb {c : ℕ} (hc : c < 3) (ω : ℕ → ℕ) (q' : ℕ) :
    subSig c ω ((D.subdivide S).nb c q') = subSig c ω q' := by
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < 4 ∧ q' = 4 * q + i :=
    ⟨q' / 4, q' % 4, Nat.mod_lt _ (by decide), by omega⟩
  by_cases h3 : i = 3
  · subst h3
    rw [sub_nb_center D S c q, subSig_apply c ω q c (by omega),
      subSig_apply c ω q 3 (by omega), ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl)]
  · by_cases hic : i = c
    · subst hic
      rw [sub_nb_self D S i q hc, subSig_apply i ω q 3 (by omega), subSig_apply i ω q i hi,
        ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    · rw [sub_nb_corner D S c i q (by omega) hic, subSig_apply c ω _ i hi,
        subSig_apply c ω q i hi, ite_eq_right (not_or.2 ⟨h3, hic⟩),
        ite_eq_right (not_or.2 ⟨h3, hic⟩)]

/-- A bound on the number of triangles around the vertices passes to the
subdivision. -/
theorem subDeg_le {deg : ℕ → ℕ} {m : ℕ} (h : ∀ v < D.nv, deg v ≤ m) (hm : 6 ≤ m) (v : ℕ) :
    D.subDeg deg v ≤ m := by
  unfold subDeg
  split_ifs with hv
  · exact h v hv
  · exact hm

/-- The Boolean check of a bound on the degrees on a range of vertices. -/
def degIn (deg : ℕ → ℕ) (m lo hi : ℕ) : Bool := allIn lo hi fun v => decide (deg v ≤ m)

theorem ok_of_degIn {deg : ℕ → ℕ} {m lo hi : ℕ} (h : degIn deg m lo hi = true) :
    ∀ v, lo ≤ v → v < hi → deg v ≤ m := forall_of_allIn h

/-! ## No two triangles share two sides -/

/-- The three neighbors of a triangle are different. -/
def DigonOK (q : ℕ) : Prop :=
  D.nb 0 q ≠ D.nb 1 q ∧ D.nb 0 q ≠ D.nb 2 q ∧ D.nb 1 q ≠ D.nb 2 q

instance (q : ℕ) : Decidable (D.DigonOK q) := by
  unfold DigonOK
  infer_instance

/-- The Boolean check of `DigonOK` on a range of triangles. -/
def digonIn (lo hi : ℕ) : Bool := allIn lo hi fun q => decide (D.DigonOK q)

theorem ok_of_digonIn {lo hi : ℕ} (h : D.digonIn lo hi = true) :
    ∀ q, lo ≤ q → q < hi → D.DigonOK q := forall_of_allIn h

variable {D S}

theorem noDigon_of_digonOK (hD : D.Valid) (h : ∀ q < D.n, D.DigonOK q) (c : Fin 3) :
    (toTriangulation hD).NoDigon c := by
  intro a b _ _ hab q heq
  have hv : D.nb a.val q.val = D.nb b.val q.val := congrArg Fin.val heq
  obtain ⟨h01, h02, h12⟩ := h q.val q.2
  have key : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ j → D.nb i q.val ≠ D.nb j q.val := by
    intro i j hi hj hij
    interval_cases i <;> interval_cases j <;>
      first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact h01.symm
      | exact h02.symm
      | exact h12.symm
  exact key _ _ a.2 b.2 (fun h' => hab (Fin.ext h')) hv

/-! ## What passes from a triangulation to its subdivision -/

/-- The tables of a triangulation with what the certificates use of it: see
the module docstring. `m` bounds the number of triangles around a vertex. -/
structure Good (D : Tables) (Y : SymTables) (deg : ℕ → ℕ) (m : ℕ) : Prop where
  valid : D.Valid
  sym : Y.Valid D
  pos : 0 < D.n
  vertex : ∀ v < D.nv, D.VertexOK deg v
  hdeg : ∀ v < D.nv, deg v ≤ m
  hm : 6 ≤ m
  conn : (toTriangulation valid).GemConnected
  digon : ∀ c, (toTriangulation valid).NoDigon c

namespace Good

variable {Y : SymTables} {deg : ℕ → ℕ} {m : ℕ}

/-- **The subdivision of a good triangulation is good.** -/
theorem subdivide (h : D.Good Y deg m) (hS : S.Valid D) :
    (D.subdivide S).Good Y.subdivide (D.subDeg deg) m :=
  have hD' : (D.subdivide S).Valid := subdivide_valid h.valid hS
  { valid := hD'
    sym := SymTables.subdivide_valid h.sym
    pos := by
      rw [subdivide_n]
      have := h.pos
      omega
    vertex := subdivide_vertexOK h.valid hS h.vertex
    hdeg := fun v _ => D.subDeg_le h.hdeg h.hm v
    hm := h.hm
    conn := gemConnected_subdivide h.valid hS hD' h.conn
    digon := fun c => noDigon_subdivide h.valid hS hD' (h.digon c) }

/-- **The number of logical qubits.** -/
theorem finrank_H1 (h : D.Good Y deg m) :
    Module.finrank (ZMod 2) (toTriangulation h.valid).homologicalCode.H1 =
      D.n - 2 * (D.nv - 2) :=
  finrank_H1_of_connected h.valid h.pos h.conn (vtxSurjective_of_vertexOK h.valid h.vertex)

/-- The part of a color certificate that depends on the triangulation. -/
theorem graph {K : ColorTables} (h : D.Good Y K.deg m) (hc : K.c < 3) (ha : K.a < 3)
    (hb : K.b < 3) (hac : K.a ≠ K.c) (hbc : K.b ≠ K.c) (hab : K.a ≠ K.b)
    (hm : m ≤ 2 * K.dmax) : K.Graph D :=
  ⟨hc, ha, hb, hac, hbc, hab, h.vertex, fun v hv => (h.hdeg v hv).trans hm⟩

end Good

end Tables

end Quantum.Stabilizer.ColorSurface
