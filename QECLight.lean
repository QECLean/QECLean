module

public import QEC.Foundations.Foundations
public import QEC.Stabilizer.Foundations
public import QEC.Stabilizer.Geometry
public import QEC.Stabilizer.Framework
public import QEC.Stabilizer.Codes.Toric
public import QEC.Stabilizer.Codes.RotatedSurface
public import QEC.Stabilizer.Codes.Color
public import QEC.Stabilizer.Codes.Repetition
public import QEC.Stabilizer.Codes.Iceberg
public import QEC.Stabilizer.Codes.Small
public import QEC.Stabilizer.Codes.Concat

/-!
# QECLight

The library without the `Codes.BivariateBicycle` umbrella, the
`Codes.HyperbolicColor` instances and the code template: the foundations, the
geometry, the whole framework, and every other code family. It is the import
surface used by `Playground.lean`.

The semi-hyperbolic color codes are left out because of their kernel checks:
one check file needs several gigabytes, and Lake runs several at once, which
the hosted environments built on this target (no swap, no cap on the number of
jobs) do not survive reliably. Their general theory, `Framework.ColorSurface`,
is included.
-/
