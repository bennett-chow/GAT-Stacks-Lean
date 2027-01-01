import CohnVossen
import Mathlib.Tactic.Linter
import Mathlib.Tactic.Linter.Lint
#lint- only unusedArguments simpNF synTaut in CohnVossen
#check @SurfaceArea.threeValues
#print axioms SurfaceArea.threeValues
#check @SurfaceArea.noNegativeBend
#print axioms SurfaceArea.noNegativeBend
#check @SurfaceArea.curvatureBudget
#print axioms SurfaceArea.curvatureBudget
