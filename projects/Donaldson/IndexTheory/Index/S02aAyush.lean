import IndexTheory.Index.S02aFromSmooth
import IndexTheory.Index.S02aSmoothGarding
import IndexTheory.Index.OneInputHeadline
import Mathlib.Tactic.Linter

/-!
# S02a and `DonaldsonGoal`

Ayush's `IndexTheory.Analysis.S02aGarding.smoothH4GardingInput` (modules `GardingAbstract`,
`GardingSmoothAssembly`, `S02aSmoothGarding`) proves `S02aSmoothInput.SmoothH4GardingInput` at every
literal geometry. With the dense transfer `S02aFromSmooth.allS02aInput_of_smooth` this gives
- `allS02aInput : SixInputsHeadline.AllS02aInput`, and then, by
  `OneInputHeadline.donaldsonGoal_of_s02a`,
- `donaldsonGoal : Donaldson.DonaldsonGoal`.
-/
noncomputable section
namespace IndexTheory.Index.S02aAyush

/-- **The smooth H4 Gårding estimate** on every closed simply connected smooth 4-manifold, at every
literal geometry (Ayush). -/
theorem allSmoothS02aInput : S02aFromSmooth.AllSmoothS02aInput :=
  fun _ _ _ _ _ _ _ g _ C q hm hq _ _ ρ a b ha hb _ Qc _ _ σ a₀ b₀ ha₀ hb₀ =>
    Analysis.S02aGarding.smoothH4GardingInput C g q hm hq Qc ρ a b ha hb σ a₀ b₀ ha₀ hb₀

/-- **S02a** (the literal Gårding estimate on Codex's Coulomb slice `K4`) on every closed simply
connected smooth 4-manifold. -/
theorem allS02aInput : SixInputsHeadline.AllS02aInput :=
  S02aFromSmooth.allS02aInput_of_smooth allSmoothS02aInput

/-- **`DonaldsonGoal`.** -/
theorem donaldsonGoal : Donaldson.DonaldsonGoal :=
  OneInputHeadline.donaldsonGoal_of_s02a allS02aInput

end IndexTheory.Index.S02aAyush
#lint- only unusedArguments simpNF checkType synTaut
