"""Emit a full replay, or replay an extension over its compiled dependencies."""
from pathlib import Path
import re, sys, tomllib

root = Path(__file__).resolve().parents[1] / "formal"
mods = tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"][0]["roots"]
assert set(mods) == {p.stem for p in root.glob("*.lean")}
# For an incremental replay, import only the previously verified dependencies.
arithmetic = {m for m in mods if m.startswith(("Dim", "Row", "Batch"))}
arithmetic.update({"PackCode", "PackTest", "Projective", "SignTest", "SquareTest"})
if sys.argv[1:] == ["--analytic"]:
    mods = [m for m in mods[:mods.index("LowerClosed")] if m not in arithmetic]
elif sys.argv[1:] == ["--high"]:
    mods = mods[mods.index("RadialFlux"):]
elif sys.argv[1:] == ["--dual"]:
    mods = mods[mods.index("RadialForm"):]
elif sys.argv[1:] == ["--moving"]:
    mods = mods[mods.index("MovingSignal"):]
elif sys.argv[1:] == ["--global"]:
    mods = mods[mods.index("TranslatedTail"):]
elif sys.argv[1:] == ["--finite-global"]:
    mods = (mods[mods.index("CapPolynomial"):mods.index("Planar")] +
            ["Dim03"] + mods[mods.index("SquareTest"):mods.index("LowerClosed")])
elif sys.argv[1:] == ["--smoothing"]:
    mods = mods[mods.index("NoiseWindow"):mods.index("AngularGamma")]
elif sys.argv[1:] == ["--radial"]:
    mods = mods[mods.index("AngularGamma"):mods.index("LabelChoice")]
elif sys.argv[1:] == ["--tiles"]:
    mods = mods[mods.index("LabelChoice"):mods.index("FiniteBits")]
elif sys.argv[1:] == ["--field"]:
    mods = mods[mods.index("FiniteBits"):mods.index("HalfChord")]
elif sys.argv[1:] == ["--rellich"]:
    mods = mods[mods.index("HalfChord"):mods.index("ScaledDual")]
elif sys.argv[1:] == ["--moments"]:
    mods = mods[mods.index("ScaledDual"):]
elif sys.argv[1:]:
    raise SystemExit("usage: replay.py [--high | --dual | --moving | --global | --finite-global | --analytic | --smoothing | --radial | --tiles | --field | --rellich | --moments]")
imports = {name for m in mods for name in
           re.findall(r"^import (\S+)", (root / (m + ".lean")).read_text(), re.M)} - set(mods)
assert all(name.startswith("Mathlib.") or
           (sys.argv[1:] == ["--moments"] and name in {"RellichClosed","Alternating","PackedProof","PackCode","RadialForm","HeatBound",
            "TraceComparison","Threshold","Rescale","Heat","Mass","Cells","Tails","Arbitrary","Coercive","Passage"}) or
           (sys.argv[1:] == ["--rellich"] and name in {"WeakCut","CovIdentity","Subcubes","ConvexTransfer","HeatBound",
            "TraceComparison","Threshold","Rescale","Heat","Mass","Cells","Tails","Arbitrary","Coercive","Passage"}) or
           (sys.argv[1:] == ["--field"] and name in {"Weak","Target","FieldKernel","FieldTransfer","HeatKernel","HeatBound",
            "TraceComparison","Threshold","Rescale","Heat","Mass","Cells","Tails","Arbitrary","Coercive","Passage"}) or
           (sys.argv[1:] == ["--tiles"] and name in {"Stripes","RadialClosed","HeatBound","TraceComparison",
            "Threshold","Rescale","Heat","Mass","Cells","Tails","Arbitrary","Coercive","Passage"}) or
           (sys.argv[1:] == ["--radial"] and name in {"HalfLineDual","BlurForm","PolarSlice","LimitKernel","DensityTransfer",
            "HeatBound","TraceComparison","Threshold","Rescale","Heat","Mass","Cells","Tails","Arbitrary","Coercive","Passage"}) or
           (sys.argv[1:] == ["--smoothing"] and name in {"LowerClosed","ModelTransfer","HeatBound",
            "TraceComparison","Threshold","Rescale","Heat","Mass","Cells","Tails","Arbitrary","Coercive","Passage"}) or
           (sys.argv[1:] == ["--analytic"] and name in arithmetic) or
           (sys.argv[1:] == ["--finite-global"] and name in {"PackCode","ScalarChecks","SineCaps",
            "Heat","HeatBound","Mass","Passage","Rescale","Tails","Threshold","TraceComparison","Arbitrary","Cells","Coercive"}) or
           (sys.argv[1:] == ["--global"] and name in {"Alternating","RadialForm","CovIdentity","Weak","Target","HeatKernel","Stripes","HalfLineDual","LimitKernel","BlurForm","PolarSlice","ModelTransfer","Three","GaussTail","ScalarBands","Cells","Coercive",
            "Heat","HeatBound","Mass","Passage","Rescale","Tails","Threshold","TraceComparison","Arbitrary"}) or
           (sys.argv[1:] and name in {"Base","Regularize","PackCode","ProjectiveSound","SignTest","GaussTail","ScalarBands","ScalarChecks","SineCaps"}) or
           (sys.argv[1:] == ["--moving"] and name in {"Alternating","RadialForm","Weak","Target","HeatKernel","HalfLineDual","LimitKernel","PolarSlice","TraceEnergy","TraceCeiling","Cells","Coercive",
            "Heat","HeatBound","Mass","Passage","Rescale","Tails","Threshold","TraceComparison","Arbitrary"}) or
           (sys.argv[1:] == ["--dual"] and name in {"Alternating","RadialForm","Weak","Target","HeatKernel","PolarSlice","Arbitrary","Cells","Coercive","Heat","HeatBound",
             "Mass","Passage","Rescale","Tails","Threshold","TraceComparison","ScalarBands","GaussTail","Upper"}) or
           (sys.argv[1:] == ["--high"] and name in {"Alternating","RadialForm","Weak","Target","HeatKernel","PolarSlice","Planar","Cells","Mass","Lower","RadialBall",
            "ArcVolume","PolarLens","HeatBound","TraceComparison","Threshold","Rescale","Heat",
            "Tails","Arbitrary","Coercive","Passage","Upper"}) for name in imports)
for name in sorted(imports):
    print("import", name)
# Some modules independently generate the same equation theorems.
# Only exact duplicates of these theorems can reuse the first kernel check.
overlap_guard = """        if let some prior := env.toKernelEnv.find? ci.name then
          let .thmInfo a := prior | throwError m!"Not a theorem {ci.name}"
          let .thmInfo b := ci | throwError m!"Not a theorem {ci.name}"
          unless (ci.name.getString! == "eq_1" || ci.name.getString! == "eq_2") && a == b do
            throwError m!"Conflicting declarations for {ci.name} in {m}"
          logInfo m!"Identical equation theorem in {m}: {ci.name}"
          continue"""
print("""import Lean.Replay
open Lean
set_option maxHeartbeats 0
run_cmd do
  let mods : List Name := [""" + ", ".join("`" + m for m in mods) + """]
  let mut env ← getEnv
  let mut safe := 0
  for m in mods do
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let (data, _) ← readModuleData (← findOLean m)
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial then
""" + overlap_guard + """
        safe := safe + 1
      cs := cs.insert ci.name ci
    let checked ← Environment.replay cs env
    for (name, ci) in cs.toList do
      if !ci.isUnsafe && !ci.isPartial && (checked.toKernelEnv.find? name).isNone then
        throwError m!"Missing declaration {name}"
    -- Preserve the entire checked kernel environment. Separate elaborator name
    -- indices keep identically named private match lemmas local to each module.
    env := Environment.ofKernelEnv checked.toKernelEnv
  logInfo m!"Kernel replay passed for {safe} safe nonpartial declarations in {mods.length} modules."
""".rstrip())
