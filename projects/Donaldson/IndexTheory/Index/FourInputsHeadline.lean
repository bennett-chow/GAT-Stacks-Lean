import IndexTheory.Index.FiveInputsPrequant
import IndexTheory.Index.S00aFromCech
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from four inputs, with S00a proved

`FiveInputsPrequant.donaldsonGoal_of_prequantization_hodge` reduces `DonaldsonGoal` to S00a,
Weil–Kostant prequantization, S02a, S03Zero and S06Zero. S00a — some spin-c structure with matching
smooth metric coframes positive for the orientation exists on every closed simply connected smooth
4-manifold — is now a theorem: `S00aFromCech.allS00aInput`. So `DonaldsonGoal` follows from
prequantization, S02a, S03Zero and S06Zero (`donaldsonGoal_of_four_inputs`).
-/
noncomputable section
namespace IndexTheory.Index.FourInputsHeadline
open FiveInputsPrequant S00bPrequantization S00aFromCech SixInputsHeadline FiveInputsHeadline
  S00TwistReduction

/-- **`DonaldsonGoal` from prequantization, S02a, S03Zero and S06Zero**, with S00a proved. -/
theorem donaldsonGoal_of_four_inputs (hP : AllPrequantization) (h2a : AllS02aInput)
    (h3 : AllS03ZeroInput) (h6 : AllS06ZeroInput) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_prequantization_hodge allS00aInput hP h2a h3 h6

end IndexTheory.Index.FourInputsHeadline
#lint- only unusedArguments simpNF checkType synTaut
