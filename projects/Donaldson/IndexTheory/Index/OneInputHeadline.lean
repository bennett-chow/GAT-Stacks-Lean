import IndexTheory.Index.MaxPoint
import IndexTheory.Index.AyushInputsHeadline
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from one input: S02a

`AyushInputsHeadline.donaldsonGoal_of_ayush_inputs` reduces `DonaldsonGoal` to two inputs:
- `AllS02aInput`, the H4 Gårding estimate (Ayush, A1);
- `S03C0.AllMaxPointInput`, the maximum-point inequality (Ayush, A2(a)).

Ayush proved the second as `IndexTheory.Analysis.MaxPoint.allMaxPointInput`, in modules
`MaxPointCore` and `MaxPoint`. These are taken verbatim from commit `bb67f527d` of branch
the project notes, stated by Bennett on 2026-10-22. So `DonaldsonGoal` now follows from
`AllS02aInput` alone.
-/
noncomputable section
namespace IndexTheory.Index.OneInputHeadline

/-- **The maximum-point input** on every closed simply connected smooth 4-manifold (Ayush, A2(a)). -/
theorem allMaxPointInput : S03C0.AllMaxPointInput :=
  Analysis.MaxPoint.allMaxPointInput

/-- **`DonaldsonGoal` from S02a alone.** -/
theorem donaldsonGoal_of_s02a (h2a : SixInputsHeadline.AllS02aInput) : Donaldson.DonaldsonGoal :=
  AyushInputsHeadline.donaldsonGoal_of_ayush_inputs h2a allMaxPointInput

end IndexTheory.Index.OneInputHeadline
#lint- only unusedArguments simpNF checkType synTaut
