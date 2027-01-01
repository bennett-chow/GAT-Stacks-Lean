/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinP.Quotient

/-!
# The Gromov–`W_p`–Wasserstein spaces at `p = 1`

`GromovWassersteinP p` and `MetricProbabilitySpace` are separate wrappers of complete separable
metric probability spaces, and `MetricMeasureSpaceP p` and `MetricMeasureSpace` are their
separation quotients. The underlying identifications are
`GromovWassersteinP.equivMetricProbabilitySpace` and the existing
`MetricMeasureSpaceP.equivMetricMeasureSpace`.

* For `1 ≤ p` both identifications are `1`-Lipschitz, because `GW_1 ≤ GW_p`.
* For `p = 1` both preserve distances, so they are isometry equivalences:
  `GromovWassersteinP.isometryEquivMetricProbabilitySpace` and
  `MetricMeasureSpaceP.isometryEquivMetricMeasureSpace`.

For `p ≠ 1` only the inequality is asserted. The exponent-one statements take the instance
`Fact ((1 : ℝ) ≤ 1)` as an argument; no global instance is added.
-/

open MeasureTheory ProbabilityMeasure
open scoped ENNReal

universe u

namespace MeasureTheory

namespace GromovWassersteinP

variable {p : ℝ}

/-- The identification of the Gromov–`W_p`–Wasserstein structure with the
Gromov–`W_1`–Wasserstein structure on the same metric probability spaces. -/
def equivMetricProbabilitySpace : GromovWassersteinP.{u} p ≃ MetricProbabilitySpace.{u} where
  toFun := toMetricProbabilitySpace
  invFun := ofMetricProbabilitySpace
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification forgets the Gromov–`W_p`–Wasserstein structure. -/
@[simp] theorem equivMetricProbabilitySpace_apply (X : GromovWassersteinP.{u} p) :
    equivMetricProbabilitySpace X = X.toMetricProbabilitySpace := rfl

/-- The inverse identification equips a metric probability space with the
Gromov–`W_p`–Wasserstein structure. -/
@[simp] theorem equivMetricProbabilitySpace_symm_apply (X : MetricProbabilitySpace.{u}) :
    (equivMetricProbabilitySpace.symm X : GromovWassersteinP.{u} p) =
      ofMetricProbabilitySpace X := rfl

/-- For `1 ≤ p`, forgetting the Gromov–`W_p`–Wasserstein structure is `1`-Lipschitz. -/
theorem lipschitzWith_equivMetricProbabilitySpace [Fact (1 ≤ p)] :
    LipschitzWith 1
      (equivMetricProbabilitySpace : GromovWassersteinP.{u} p → MetricProbabilitySpace.{u}) :=
  LipschitzWith.of_edist_le edist_toMetricProbabilitySpace_le

/-- At exponent one the Gromov–`W_p`–Wasserstein distance is the Gromov–`W_1`–Wasserstein
distance of the underlying metric probability spaces. -/
theorem edist_toMetricProbabilitySpace_one [Fact ((1 : ℝ) ≤ 1)]
    (X Y : GromovWassersteinP.{u} 1) :
    edist X.toMetricProbabilitySpace Y.toMetricProbabilitySpace = edist X Y :=
  (gromovWasserstein_one _ _).symm

/-- **The `p = 1` bridge for metric probability spaces.** At exponent one the
Gromov–`W_p`–Wasserstein space is isometric to `MetricProbabilitySpace`. -/
def isometryEquivMetricProbabilitySpace [Fact ((1 : ℝ) ≤ 1)] :
    GromovWassersteinP.{u} 1 ≃ᵢ MetricProbabilitySpace.{u} where
  toEquiv := equivMetricProbabilitySpace
  isometry_toFun := fun X Y => edist_toMetricProbabilitySpace_one X Y

/-- The `p = 1` bridge forgets the Gromov–`W_p`–Wasserstein structure. -/
@[simp] theorem isometryEquivMetricProbabilitySpace_apply [Fact ((1 : ℝ) ≤ 1)]
    (X : GromovWassersteinP.{u} 1) :
    isometryEquivMetricProbabilitySpace X = X.toMetricProbabilitySpace := rfl

end GromovWassersteinP

namespace MetricMeasureSpaceP

variable {p : ℝ} [Fact (1 ≤ p)]

/-- The exponent-independence bijection sends the class of a representative to the
first-moment class of the same representative. -/
@[simp] theorem equivMetricMeasureSpace_mk (X : GromovWassersteinP.{u} p) :
    equivMetricMeasureSpace (SeparationQuotient.mk X : MetricMeasureSpaceP.{u} p) =
      SeparationQuotient.mk X.toMetricProbabilitySpace := rfl

/-- For `1 ≤ p` the Gromov–`W_1`–Wasserstein distance of two metric-measure classes is at most
their Gromov–`W_p`–Wasserstein distance. -/
theorem edist_equivMetricMeasureSpace_le (x y : MetricMeasureSpaceP.{u} p) :
    edist (equivMetricMeasureSpace x) (equivMetricMeasureSpace y) ≤ edist x y := by
  obtain ⟨X, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨Y, rfl⟩ := SeparationQuotient.surjective_mk y
  rw [equivMetricMeasureSpace_mk, equivMetricMeasureSpace_mk, SeparationQuotient.edist_mk,
    SeparationQuotient.edist_mk]
  exact GromovWassersteinP.edist_toMetricProbabilitySpace_le X Y

/-- For `1 ≤ p` the exponent-independence bijection is `1`-Lipschitz. -/
theorem lipschitzWith_equivMetricMeasureSpace :
    LipschitzWith 1
      (equivMetricMeasureSpace : MetricMeasureSpaceP.{u} p → MetricMeasureSpace.{u}) :=
  LipschitzWith.of_edist_le edist_equivMetricMeasureSpace_le

/-- At exponent one the exponent-independence bijection preserves distances. -/
theorem edist_equivMetricMeasureSpace_one [Fact ((1 : ℝ) ≤ 1)]
    (x y : MetricMeasureSpaceP.{u} 1) :
    edist (equivMetricMeasureSpace x) (equivMetricMeasureSpace y) = edist x y := by
  obtain ⟨X, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨Y, rfl⟩ := SeparationQuotient.surjective_mk y
  rw [equivMetricMeasureSpace_mk, equivMetricMeasureSpace_mk, SeparationQuotient.edist_mk,
    SeparationQuotient.edist_mk]
  exact GromovWassersteinP.edist_toMetricProbabilitySpace_one X Y

/-- **The `p = 1` bridge for metric-measure classes.** At exponent one the space
`(𝕄, d_{GW_p})` is isometric to `(𝕄, d_{GW_1})`, through the exponent-independence
bijection. -/
noncomputable def isometryEquivMetricMeasureSpace [Fact ((1 : ℝ) ≤ 1)] :
    MetricMeasureSpaceP.{u} 1 ≃ᵢ MetricMeasureSpace.{u} where
  toEquiv := equivMetricMeasureSpace
  isometry_toFun := fun x y => edist_equivMetricMeasureSpace_one x y

/-- The `p = 1` bridge sends each class to the first-moment class of the same
representative. -/
@[simp] theorem isometryEquivMetricMeasureSpace_ofProbabilityMeasure [Fact ((1 : ℝ) ≤ 1)]
    {X : Type u} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    isometryEquivMetricMeasureSpace (ofProbabilityMeasure (p := 1) μ) =
      MetricMeasureSpace.ofProbabilityMeasure μ := rfl

end MetricMeasureSpaceP

end MeasureTheory
