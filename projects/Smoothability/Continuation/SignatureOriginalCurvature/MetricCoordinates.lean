import Continuation.SignatureOriginalCurvature.MetricSymmetries
import Continuation.SignatureCurvatureAlgebra.CurvatureTensor4
import Continuation.DiracPontryagin.PontryaginForm

/-! Original four-dimensional frame coordinates, computed from the original metric curvature. -/

namespace IndexTheory.MetricCurvature4

noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open CurvatureCoordinates4

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M]

def frameTensor (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) : ℝ :=
  metricRm04At g x (vec4 (frame k) (frame l) (frame j) (frame i))

theorem frameTensor_eq_neg (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l =
      -metricRm04At g x (vec4 (frame i) (frame j) (frame k) (frame l)) := by
  exact (metricRm04At_swap_pairs g x (frame k) (frame l) (frame j) (frame i)).trans
    (metricRm04At_antisymm_first g x (frame j) (frame i) (frame k) (frame l))

theorem frameTensor_skew_first
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l = -frameTensor g x frame j i k l := by
  exact metricRm04At_antisymm_last g x (frame k) (frame l) (frame j) (frame i)

theorem frameTensor_skew_last
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l = -frameTensor g x frame i j l k := by
  exact metricRm04At_antisymm_first g x (frame k) (frame l) (frame j) (frame i)

theorem frameTensor_pair_swap
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l = frameTensor g x frame k l i j := by
  rw [frameTensor_eq_neg, frameTensor_eq_neg]
  congr 1
  exact metricRm04At_swap_pairs g x (frame i) (frame j) (frame k) (frame l)

theorem frameTensor_bianchi
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    frameTensor g x frame i j k l + frameTensor g x frame j k i l +
      frameTensor g x frame k i j l = 0 := by
  simp only [frameTensor_eq_neg]
  have h := metricRm04At_cyclic_eq_zero g x (frame i) (frame j) (frame k) (frame l)
  linarith

/-- The twenty coordinates are computed from the canonical metric curvature. -/
def coefficients (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) : Coefficients :=
  ofTensor (frameTensor g x frame)

theorem tensor_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (i j k l : Fin 4) :
    tensor (coefficients g x frame) i j k l = frameTensor g x frame i j k l :=
  tensor_ofTensor _ (frameTensor_skew_first g x frame) (frameTensor_skew_last g x frame)
    (frameTensor_pair_swap g x frame) (frameTensor_bianchi g x frame) i j k l

end
end IndexTheory.MetricCurvature4
