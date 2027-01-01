import DiskUnion
import Mathlib.Tactic.Linter
import Mathlib.Tactic.Linter.Lint
#lint- only unusedArguments simpNF synTaut in DiskUnion
#check @SurfaceArea.cornerLoss
#print axioms SurfaceArea.cornerLoss
#check @SurfaceArea.throughEvents
#print axioms SurfaceArea.throughEvents
#check @SurfaceArea.diskComparison
#print axioms SurfaceArea.diskComparison
#check @SurfaceArea.byDisks
#print axioms SurfaceArea.byDisks
