import IndexTheory.Index.S03ZeroAssembly
import IndexTheory.Index.TwoInputsHeadline
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from Ayush's two inputs: S02a and the maximum-point input

`TwoInputsHeadline.donaldsonGoal_of_two_inputs` reduces `DonaldsonGoal` to S02a and S03Zero.
`S03ZeroAssembly.allS03ZeroInput_of_inputs` proves S03Zero from the maximum-point input
(`S03C0.AllMaxPointInput`, the C⁰ bound) and S02a. So `DonaldsonGoal` follows from:
- S02a: the H4 Gårding estimate for d⁺ on the Coulomb slice (`SixInputsHeadline.AllS02aInput`);
- the maximum-point input (`S03C0.AllMaxPointInput`).
-/
noncomputable section
namespace IndexTheory.Index.AyushInputsHeadline

/-- **`DonaldsonGoal` from S02a and the maximum-point input.** -/
theorem donaldsonGoal_of_ayush_inputs (h2a : SixInputsHeadline.AllS02aInput)
    (hmax : S03C0.AllMaxPointInput) : Donaldson.DonaldsonGoal :=
  TwoInputsHeadline.donaldsonGoal_of_two_inputs h2a
    (S03ZeroAssembly.allS03ZeroInput_of_inputs hmax h2a)

end IndexTheory.Index.AyushInputsHeadline
#lint- only unusedArguments simpNF checkType synTaut
