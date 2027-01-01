/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinP.Space
import RicciFlow.MeasureTheory.WassersteinOne.Space

/-!
# The `p`-transport space at `p = 1` is the first-moment transport space

`WassersteinP p X` and `WassersteinOne X` are separate wrappers of `ProbabilityMeasure X`.
`WassersteinP.equivWassersteinOne` identifies their points for every exponent `p`.

* For `1 ≤ p` the identification is `1`-Lipschitz from the `p`-transport metric to the
  first-moment transport metric (`WassersteinP.lipschitzWith_equivWassersteinOne`).
* For `p = 1` it preserves distances, so it is an isometry equivalence
  `WassersteinP.isometryEquivWassersteinOne : WassersteinP 1 X ≃ᵢ WassersteinOne X`.

The exponent-one metric needs the instance `Fact ((1 : ℝ) ≤ 1)`. No global instance is added:
the exponent-one statements take it as an instance argument, which a caller supplies with
`haveI : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩`.
-/

open MeasureTheory ProbabilityMeasure
open scoped ENNReal

namespace MeasureTheory.WassersteinP

variable {p : ℝ} {X : Type*} [MeasurableSpace X]

/-- The identification of the `p`-transport space with the first-moment transport space: the
identity on underlying probability measures. -/
def equivWassersteinOne : WassersteinP p X ≃ WassersteinOne X where
  toFun μ := WassersteinOne.ofProbabilityMeasure μ.toProbabilityMeasure
  invFun μ := ofProbabilityMeasure μ.toProbabilityMeasure
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification keeps the underlying probability measure. -/
@[simp] theorem toProbabilityMeasure_equivWassersteinOne (μ : WassersteinP p X) :
    (equivWassersteinOne μ).toProbabilityMeasure = μ.toProbabilityMeasure := rfl

/-- The inverse identification keeps the underlying probability measure. -/
@[simp] theorem toProbabilityMeasure_equivWassersteinOne_symm (μ : WassersteinOne X) :
    (equivWassersteinOne.symm μ : WassersteinP p X).toProbabilityMeasure =
      μ.toProbabilityMeasure := rfl

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- For `1 ≤ p` the first-moment transport distance is at most the `p`-transport
distance. -/
theorem edist_equivWassersteinOne_le [Fact (1 ≤ p)] (μ ν : WassersteinP p X) :
    edist (equivWassersteinOne μ) (equivWassersteinOne ν) ≤ edist μ ν :=
  wassersteinOnePrimal_le_wassersteinPrimal Fact.out _ _

/-- For `1 ≤ p` the identification with the first-moment transport space is
`1`-Lipschitz. -/
theorem lipschitzWith_equivWassersteinOne [Fact (1 ≤ p)] :
    LipschitzWith 1 (equivWassersteinOne : WassersteinP p X → WassersteinOne X) :=
  LipschitzWith.of_edist_le edist_equivWassersteinOne_le

/-- For `1 ≤ p` the identification with the first-moment transport space is continuous. -/
theorem continuous_equivWassersteinOne [Fact (1 ≤ p)] :
    Continuous (equivWassersteinOne : WassersteinP p X → WassersteinOne X) :=
  lipschitzWith_equivWassersteinOne.continuous

/-- At exponent one the identification preserves the transport distance. -/
theorem edist_equivWassersteinOne_one [Fact ((1 : ℝ) ≤ 1)] (μ ν : WassersteinP 1 X) :
    edist (equivWassersteinOne μ) (equivWassersteinOne ν) = edist μ ν :=
  (wassersteinPrimal_one _ _).symm

/-- **The `p = 1` bridge.** The `p`-transport space at exponent one is isometric to the
first-moment transport space `WassersteinOne X`, through the identity on underlying
probability measures. -/
def isometryEquivWassersteinOne [Fact ((1 : ℝ) ≤ 1)] : WassersteinP 1 X ≃ᵢ WassersteinOne X where
  toEquiv := equivWassersteinOne
  isometry_toFun := fun μ ν => edist_equivWassersteinOne_one μ ν

/-- The `p = 1` bridge keeps the underlying probability measure. -/
@[simp] theorem toProbabilityMeasure_isometryEquivWassersteinOne [Fact ((1 : ℝ) ≤ 1)]
    (μ : WassersteinP 1 X) :
    (isometryEquivWassersteinOne μ).toProbabilityMeasure = μ.toProbabilityMeasure := rfl

/-- The inverse `p = 1` bridge keeps the underlying probability measure. -/
@[simp] theorem toProbabilityMeasure_isometryEquivWassersteinOne_symm [Fact ((1 : ℝ) ≤ 1)]
    (μ : WassersteinOne X) :
    (isometryEquivWassersteinOne.symm μ : WassersteinP 1 X).toProbabilityMeasure =
      μ.toProbabilityMeasure := rfl

end MeasureTheory.WassersteinP
