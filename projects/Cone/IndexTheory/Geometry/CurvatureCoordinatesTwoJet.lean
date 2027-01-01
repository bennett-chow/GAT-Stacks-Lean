import IndexTheory.Geometry.CurvatureEuclideanCoefficients
import IndexTheory.Geometry.MetricCoefficientCurvature

/-! # Covariant curvature in a fixed basis from the actual metric two-jet -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The covariant curvature coordinates in any fixed four-frame, constructed
from the coefficient matrix two-jet in the inherited Euclidean chart. -/
def covariantCurvatureCoordinatesOfTwoJet (b : Fin 4 → E)
    (J : MatJet E (finrank ℝ E)) (s : Fin 4 → Fin 4) : ℝ :=
  ∑ t : Fin 4 → Fin (finrank ℝ E),
    (∏ i, (chartModelBasis E).repr (b (s i)) (t i)) *
      (∑ l, jetRiemann (chartModelBasis E) J (t 2) (t 0) (t 1) l * J.1 (t 3) l)

/-- These covariant curvature coordinates vary continuously with the metric
matrix two-jet wherever its zero-order matrix is nonsingular. -/
theorem continuousAt_covariantCurvatureCoordinatesOfTwoJet
    (b : Fin 4 → E) {J : MatJet E (finrank ℝ E)}
    (hdet : (Matrix.of J.1).det ≠ 0) :
    ContinuousAt (fun K => covariantCurvatureCoordinatesOfTwoJet b K) J := by
  apply continuousAt_pi.mpr; intro s
  have hR (t : Fin 4 → Fin (finrank ℝ E)) (l : Fin (finrank ℝ E)) :
      ContinuousAt (fun K => jetRiemann (chartModelBasis E) K (t 2) (t 0) (t 1) l) J :=
    (contDiffAt_jetRiemann (chartModelBasis E) hdet (t 2) (t 0) (t 1) l).continuousAt
  have hV (i j : Fin (finrank ℝ E)) : ContinuousAt (fun K : MatJet E (finrank ℝ E) => K.1 i j) J :=
    (contDiff_jetVal i j).continuous.continuousAt
  unfold covariantCurvatureCoordinatesOfTwoJet
  fun_prop

private theorem tensor_apply_basisExpansion
    (R : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (v : Fin 4 → E) :
    R v = ∑ t : Fin 4 → Fin (finrank ℝ E),
      (∏ i, (chartModelBasis E).repr (v i) (t i)) *
        R (fun i => chartModelBasis E (t i)) := by
  classical
  have hv : v = fun i => ∑ j, (chartModelBasis E).repr (v i) j • chartModelBasis E j :=
    funext fun i => ((chartModelBasis E).sum_repr (v i)).symm
  calc
    R v = R (fun i => ∑ j, (chartModelBasis E).repr (v i) j • chartModelBasis E j) :=
      congrArg R hv
    _ = ∑ t : Fin 4 → Fin (finrank ℝ E),
        R (fun i => (chartModelBasis E).repr (v i) (t i) • chartModelBasis E (t i)) :=
      R.toMultilinearMap.map_sum _
    _ = _ := by simp only [R.map_smul_univ, smul_eq_mul]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The finite two-jet formula is exactly the actual covariant Riemann tensor
in the requested fixed frame; no curvature or derivative compatibility is
assumed. -/
theorem metricRm04At_onOpen_eq_covariantCurvatureCoordinatesOfTwoJet
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (x : U) (b : Fin 4 → E) (s : Fin 4 → Fin 4) :
    let G : E → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ :=
      fun y a c => metricCoefficientsOnOpen U g y (chartModelBasis E a) (chartModelBasis E c)
    metricRm04At g x (fun i => b (s i)) =
      covariantCurvatureCoordinatesOfTwoJet b
        (G x, fderiv ℝ G x, fderiv ℝ (fderiv ℝ G) x) s := by
  intro G
  erw [tensor_apply_basisExpansion (E := E) (metricRm04At g x)]
  unfold covariantCurvatureCoordinatesOfTwoJet
  apply Finset.sum_congr rfl; intro t _
  congr 1
  have ht : (fun i => chartModelBasis E (t i)) =
      vec4 (I := 𝓘(ℝ,E)) (x := x) (chartModelBasis E (t 0)) (chartModelBasis E (t 1))
        (chartModelBasis E (t 2)) (chartModelBasis E (t 3)) := by
    funext i; fin_cases i <;> rfl
  erw [ht, metricRm04At_onOpen_eq_sum_chartRiemannTensor U g x]
  apply Finset.sum_congr rfl; intro l _
  rw [chartRiemannTensor_eq_metricCoefficients_twoJet U g x x]

end IndexTheory
