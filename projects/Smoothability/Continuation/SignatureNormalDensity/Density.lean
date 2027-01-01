import Continuation.SignatureNormalDensity.Parametric
import Continuation.SignatureNormalChart.Radius

/-! The unchanged chosen normal-chart Gram matrix and metric density. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open NormalCoordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

def normalChartDensity (g : SmoothRiemannianMetric I M) (p : M) : E → ℝ :=
  paramDensity (I := I) g (expMapDiffeo (I := I) g p)

@[simp] lemma normalChartDensity_apply
    (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    normalChartDensity (I := I) g p w =
      paramDensity (I := I) g (expMapDiffeo (I := I) g p) w := rfl

def normalGramMatrix (g : SmoothRiemannianMetric I M) (p : M) :
    E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p)

@[simp] lemma normalGram_apply
    (g : SmoothRiemannianMetric I M) (p : M) (w : E)
    (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix (I := I) g p w i j =
      g.inner (expMapDiffeo (I := I) g p w)
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) w (chartModelBasis E i))
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) w (chartModelBasis E j)) :=
  rfl

lemma normalDensity_det
    (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    normalChartDensity (I := I) g p w =
      Real.sqrt (normalGramMatrix (I := I) g p w).det :=
  rfl

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
