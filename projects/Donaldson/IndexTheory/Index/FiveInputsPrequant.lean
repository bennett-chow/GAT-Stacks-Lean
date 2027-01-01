import IndexTheory.Index.FiveInputsHodge
import IndexTheory.Index.S00bPrequantization
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` with S00b replaced by prequantization

`FiveInputsHodge.donaldsonGoal_of_five_inputs_hodge` reduces `DonaldsonGoal` to five inputs: S00a,
S00b, S02a, S03Zero and S06Zero. The twisting input S00b follows from Weil–Kostant
prequantization on closed simply connected smooth 4-manifolds
(`S00bPrequantization.allS00bInput_of_prequantization`). So `DonaldsonGoal` follows from S00a,
`AllPrequantization`, S02a, S03Zero and S06Zero (`donaldsonGoal_of_prequantization_hodge`).

`AllPrequantization` asks, for every integral class `a ∈ H²(M;ℤ)`, for a closed real 2-form `Ω`
with de Rham class the real image of `a` and a circle cocycle with connection one-forms `θ_k`
satisfying `dθ_k = Ω` and `L_ab⁻¹ dL_ab = 2πi (θ_b − θ_a)`. It involves no spin-c objects.
-/
noncomputable section
namespace IndexTheory.Index.FiveInputsPrequant
open FiveInputsHodge S00bPrequantization SixInputsHeadline SixInputsVanish FiveInputsHeadline
  S00TwistReduction

/-- **`DonaldsonGoal` from S00a, prequantization, S02a, S03Zero and S06Zero.** -/
theorem donaldsonGoal_of_prequantization_hodge (ha : AllS00aInput) (hP : AllPrequantization)
    (h2a : AllS02aInput) (h3 : AllS03ZeroInput) (h6 : AllS06ZeroInput) :
    Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_five_inputs_hodge ha (allS00bInput_of_prequantization hP) h2a h3 h6

end IndexTheory.Index.FiveInputsPrequant
#lint- only unusedArguments simpNF checkType synTaut
