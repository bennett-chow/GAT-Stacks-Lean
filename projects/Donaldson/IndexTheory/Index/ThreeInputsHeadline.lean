import IndexTheory.Index.FourInputsHeadline
import IndexTheory.Index.PrequantMain
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from three inputs: S02a, S03Zero and S06Zero

`FourInputsHeadline.donaldsonGoal_of_four_inputs` reduces `DonaldsonGoal` to Weil–Kostant
prequantization, S02a, S03Zero and S06Zero. Prequantization is now a theorem:
`PrequantizationProof.allPrequantization` (every integral class of a compact Hausdorff smooth
4-manifold is the curvature class of a circle bundle with connection). Together with
`S00aFromCech.allS00aInput` (spin-c existence) and `FiveInputsHodge.allH1VanishInput`
(H1 vanishing), all of the topological and bundle-theoretic inputs are proved, and `DonaldsonGoal`
follows from the three analytic inputs:
* S02a — the H4 Gårding estimate for d⁺ on the Coulomb slice (Ayush, A1);
* S03Zero — the uniform coefficient-H4 bound at the zero background;
* S06Zero — orientability of the moduli atlas near compact sets at the zero background.
-/
noncomputable section
namespace IndexTheory.Index.ThreeInputsHeadline
open FourInputsHeadline PrequantizationProof SixInputsHeadline FiveInputsHeadline

/-- **`DonaldsonGoal` from S02a, S03Zero and S06Zero.** -/
theorem donaldsonGoal_of_three_inputs (h2a : AllS02aInput) (h3 : AllS03ZeroInput)
    (h6 : AllS06ZeroInput) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_four_inputs allPrequantization h2a h3 h6

end IndexTheory.Index.ThreeInputsHeadline
#lint- only unusedArguments simpNF checkType synTaut
