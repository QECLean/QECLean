module

public import QEC.Stabilizer.Codes.HyperbolicColor.C21120.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C21504.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C23040.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C31200.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C34944.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C78336.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C80640.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C97152a.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C97152b.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C124800.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C194304.Code
public import QEC.Stabilizer.Codes.HyperbolicColor.C238080.Code

/-!
# The large semi-hyperbolic color codes

The codes of `QEC/Stabilizer/Codes/HyperbolicColor/` on more than 20 000
qubits, from `[[21120, 444, 32]]` upwards. Their kernel checks take about an
hour and a half in total, so they are not part of the default target:
`QEC.Stabilizer.Codes.HyperbolicColor` imports only the thirteen smaller codes.

Do not `lake build QECHyperbolicLarge` on a cold cache: Lake would run several
check files at once, each needing gigabytes. Build the instances first, one
file at a time under the memory guard,

```
scripts/hypcolor/build.sh C21120 C21504 …
```

and then this target only replays them. See the README of the directory.
-/
