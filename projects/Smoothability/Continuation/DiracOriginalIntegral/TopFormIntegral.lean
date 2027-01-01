import Continuation.DiracOriginalIntegral.TopFormDensity
import Continuation.SpinCCompatibility.VolumeCompatibility

/-! The original metric-density integral of an original smooth top form. -/

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure MeasureTheory Set

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integral of an oriented top form, computed using any smooth Riemannian metric. -/
def integralTopForm (α : DifferentialForm I M n) : ℝ :=
  ∫ x, topFormDensity g o α x ∂riemannianVolumeMeasure (I := I) (M := M) g

/-- Integral over a subset of the oriented manifold. -/
def integralTopFormOn (α : DifferentialForm I M n) (s : Set M) : ℝ :=
  ∫ x in s, topFormDensity g o α x ∂riemannianVolumeMeasure (I := I) (M := M) g

@[simp]
theorem integralTopFormOn_univ (α : DifferentialForm I M n) :
    integralTopFormOn g o α univ = integralTopForm g o α := by
  simp [integralTopFormOn, integralTopForm]

end IndexTheory
