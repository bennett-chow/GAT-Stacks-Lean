import IndexTheory.Geometry.EulerDensity4
import DifferentialGeometry.Topology.Homology.EulerCharacteristic
import DifferentialGeometry.Topology.Manifold.Orientation

/-!
# Elaborated target propositions

Every declaration in this file is a definition of a proposition. It does not
provide a term proving that proposition. There are no mathematical axioms or
admitted proofs here. The boundary and ALE geometric interfaces are specified
in the blueprint and must be implemented before public theorem binders freeze.

The compact and closed proofs are in `Geometry.CompactChernGaussBonnet` and
`Geometry.ClosedChernGaussBonnet`. This file records their target propositions.
For ALE targets, the end-cardinality function must be produced by actual
geometric end data, not chosen to make the equality hold.
-/

namespace IndexTheory.Skeleton

noncomputable section
open scoped Manifold ContDiff BigOperators
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M

/-- Independent ordinary singular-homology Euler characteristic, cast to the reals. -/
def eulerCharacteristicReal (M : Type) [TopologicalSpace M] : ℝ :=
  (DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of M) : ℝ)

/-- The closed formula's equality, proved under compact oriented hypotheses in
`Geometry.ClosedChernGaussBonnet`. -/
def ClosedFormula (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) : Prop :=
  (∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) =
    eulerCharacteristicReal M

/-- Analytic content to prove, rather than hide, in the ALE theorem. -/
def CurvatureIntegrable (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) : Prop :=
  Integrable (riemannNormSq g) (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) ∧
    Integrable (ricciNormSq g) (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) ∧
    Integrable (fun x => (DifferentialGeometry.Geometry.Curvature.metricScalarAt g x) ^ 2)
      (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g)

/-- Scalar target after the geometric end object supplies its actual group orders.
This is an equation specification, NOT a statement that arbitrary inputs are ALE. -/
def ALEFormula {End : Type} [Fintype End]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (groupOrder : End → ℕ+) : Prop :=
  (∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) =
    eulerCharacteristicReal M - ∑ j : End, 1 / (groupOrder j : ℝ)

/-- Full ALE target package: topology and convergence are conclusions too.
Actual ALE end geometry must supply the hypotheses and these group orders. -/
def ALEConclusions {End : Type} [Fintype End]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (groupOrder : End → ℕ+) : Prop :=
  DifferentialGeometry.Homology.finiteHomologyType ℚ (TopCat.of M) ∧
    CurvatureIntegrable g ∧ ALEFormula g groupOrder

/-- Ricci-flat energy equation to derive from actual ALE geometry and Ricci-flatness. -/
def RicciFlatALEEnergyFormula {End : Type} [Fintype End]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (groupOrder : End → ℕ+) : Prop :=
  (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) =
    32 * Real.pi ^ 2 * (eulerCharacteristicReal M - ∑ j : End, 1 / (groupOrder j : ℝ))

end

section CompactGoal
open scoped Manifold ContDiff
open DifferentialGeometry

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Exact quantified oriented compact goal, using the existing orientation.
This is a proposition definition. Its proof is `IndexTheory.closed_theorem_goal`
in `Geometry.ClosedChernGaussBonnet`.
Compactness supplies sigma-compactness. Empty and disconnected M are allowed. -/
def ClosedTheoremGoal : Prop :=
  ∀ (_o : DifferentialGeometry.ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M),
    DifferentialGeometry.Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      CurvatureIntegrable g ∧ ClosedFormula g

end CompactGoal
end IndexTheory.Skeleton
