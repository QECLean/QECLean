module

public import QEC.Stabilizer.Codes._TEMPLATE
public import QEC.Stabilizer.Codes.Toric
public import QEC.Stabilizer.Codes.RotatedSurface
public import QEC.Stabilizer.Codes.Color
public import QEC.Stabilizer.Codes.HyperbolicColor
public import QEC.Stabilizer.Codes.Repetition
public import QEC.Stabilizer.Codes.Iceberg
public import QEC.Stabilizer.Codes.BivariateBicycle
public import QEC.Stabilizer.Codes.Small
public import QEC.Stabilizer.Codes.Concat

/-!
# Codes

Concrete stabilizer codes, by family:

- `Small`: single codes on a fixed number of qubits (the `[[4, 1, 2]]`,
  `[[4, 2, 2]]`, `[[6, 2, 2]]`, `[[5, 1, 3]]`, Steane `[[7, 1, 3]]` and Shor
  `[[9, 1, 3]]` codes) and the quantum Hamming family.
- `Repetition`: the repetition codes.
- `Iceberg`: the `[[2m, 2m − 2, 2]]` iceberg codes.
- `Toric`: the `L × L` toric code.
- `RotatedSurface`: the rotated surface code.
- `Color`: the triangular honeycomb color codes.
- `HyperbolicColor`: semi-hyperbolic color codes on closed surfaces, with
  kernel-checked distances.
- `BivariateBicycle`: the bivariate bicycle codes.
- `Concat`: concatenated codes, instances of `Framework/Concatenation` (the
  concatenated Steane code `[[49, 1, 9]]`).
- `_TEMPLATE`: the structure every code file follows.
-/
