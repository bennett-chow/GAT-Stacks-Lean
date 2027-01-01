import IndexTheory.Index.S06AirConsumer
import IndexTheory.Index.ThreeInputsHeadline
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from two inputs: S02a and S03Zero

`ThreeInputsHeadline.donaldsonGoal_of_three_inputs` reduces `DonaldsonGoal` to S02a, S03Zero and
S06Zero. S06Zero is now a theorem.
- Air proved the neighbourhood kernel-orientation field for the original literal SW operators
  (branch the project notes, commit `89d33231`).
- `S06AirConsumer` (Pro's copy of Air's recipient probe) applies that field to Pro's T3-guarded target
  `LiteralS06FieldGlueT3.literalS06FieldZeroT3`, and Pro's atlas glue
  (`S06FieldHeadlineT3.allS06ZeroInput_of_quotientFieldT3`) turns it into `AllS06ZeroInput`.
- It is compiled in Pro's supplement mirror the project notes.

`DonaldsonGoal` therefore follows from the two remaining analytic inputs:
- S02a: the H4 Gårding estimate for d⁺ on the Coulomb slice (Ayush, A1);
- S03Zero: the uniform coefficient-H4 bound at the zero background (Pro's reduction to Ayush's
  max-point lemma and A1 is in progress).
-/
noncomputable section
namespace IndexTheory.Index.TwoInputsHeadline
open FiveInputsHeadline SixInputsHeadline

/-- **S06Zero**: orientability of the moduli atlas near compact sets, at the zero background, on
every closed simply connected smooth 4-manifold. -/
theorem allS06ZeroInput : AllS06ZeroInput :=
  S06AirConsumer.allS06ZeroInput

/-- **`DonaldsonGoal` from S02a and S03Zero.** -/
theorem donaldsonGoal_of_two_inputs (h2a : AllS02aInput) (h3 : AllS03ZeroInput) :
    Donaldson.DonaldsonGoal :=
  ThreeInputsHeadline.donaldsonGoal_of_three_inputs h2a h3 allS06ZeroInput

end IndexTheory.Index.TwoInputsHeadline
#lint- only unusedArguments simpNF checkType synTaut
