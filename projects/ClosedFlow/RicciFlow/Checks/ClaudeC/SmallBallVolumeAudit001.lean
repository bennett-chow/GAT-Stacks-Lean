/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SmallBallGaussianVolume

/-! # Audit: small-ball Gaussian volume asymptotics (Lane C) -/

#check @RicciFlow.Bamler.Structure.smallBallGaussianVolumeU
#check @RicciFlow.Bamler.Structure.smallBallGaussianVolume

example : RicciFlow.Bamler.Structure.SmallBallGaussianVolumeStatementU.{0} :=
  RicciFlow.Bamler.Structure.smallBallGaussianVolumeU
example : RicciFlow.Bamler.Structure.SmallBallGaussianVolumeStatementU.{3} :=
  RicciFlow.Bamler.Structure.smallBallGaussianVolumeU

#print axioms RicciFlow.Bamler.Structure.smallBallGaussianVolumeU
#print axioms RicciFlow.Bamler.Structure.smallBallGaussianVolume
#print axioms RicciFlow.Analysis.Heat.BlowUp.chartDensity_mul_setIntegral_modelHaar
#print axioms RicciFlow.Bamler.Structure.eventually_blowup_distance_bounds

/-! Non-circularity: the transitive constant closure of the headline proof mentions no box,
star-cover or smooth-subset declaration (the frozen statement's module imports such files, but
the proof term does not use them). -/

open Lean in
/-- All constants reachable from `n` through types and values. -/
partial def smallBallClosure (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : List Name := [n]
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | c :: rest =>
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      if let some ci := env.find? c then
        for d in ci.type.getUsedConstants do stack := d :: stack
        if let some v := ci.value? (allowOpaque := true) then
          for d in v.getUsedConstants do stack := d :: stack
  return seen

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let s := smallBallClosure env `RicciFlow.Bamler.Structure.smallBallGaussianVolumeU
  let bad := s.toList.filter fun n =>
    let t := n.toString
    (t.splitOn "Box").length > 1 || (t.splitOn "StarCover").length > 1 ||
      (t.splitOn "SmoothSubset").length > 1 || (t.splitOn "bamStruct").length > 1
  logInfo m!"closure size {s.size}; forbidden constants: {bad}"
