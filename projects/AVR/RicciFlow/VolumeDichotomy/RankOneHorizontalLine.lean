import RicciFlow.VolumeDichotomy.SimpleTopLine
import RicciFlow.VolumeDichotomy.HorizontalCurvatureJets

/-! The top curvature line in a synchronous horizontal Hodge frame.
The derivative comes from ambient curvature jets and the derivative of the
normal field. No derivative of the spectral projection is assumed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Manifold chain rule for the actual projection coefficients. -/
theorem horizontalTopLineProjection_directional_derivative
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (w : TangentSpace I x)
    (hP : DifferentiableAt ℝ topLineProjection (horizontalHodgeSectionalMatrix g Y x)) :
    mvfderiv (I := I) (fun y => topLineProjection (horizontalHodgeSectionalMatrix g Y y)) x w =
      fderiv ℝ topLineProjection (horizontalHodgeSectionalMatrix g Y x)
        (mvfderiv (I := I) (horizontalHodgeSectionalMatrix g Y) x w) := by
  have h := mvfderiv_comp_apply x hP.mdifferentiableAt
    ((horizontalHodgeSectionalMatrix_contMDiffAt g Y x).mdifferentiableAt (by simp)) w
  rw [mvfderiv_eq_fderiv] at h
  exact h

/-- Actual directional derivatives of the genuine top-line projection tend
to zero at varying basepoints in synchronous horizontal frames. -/
theorem horizontalTopLineProjection_derivative_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (X v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hframe : ∀ n, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) (x n))
    (hsync : ∀ n, SynchronousHorizontalAlongAt (g n) (X n) (v n) (Y n) (x n))
    (hX : ∀ n, tangentMetricNorm (g n) (x n) (X n (x n)) ≤ 1)
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    (hradial : Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n) (X n (x n)))) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 (rankOneDiagonal a))) :
    Tendsto (fun n => mvfderiv (I := I)
      (fun y => topLineProjection (horizontalHodgeSectionalMatrix (g n) (Y n) y))
        (x n) (X n (x n))) atTop (𝓝 0) := by
  have hD := horizontalHodgeSectionalMatrix_derivative_matrix_tendsto_zero
    g X v Y x hframe hsync hX hB hjet hradial
  have h := topLineProjection_applied_jet_tendsto_zero ha hmatrix hD
  have hsmooth := ((topLineProjection_contDiffAt_rankOne ha).1.of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hevent : ∀ᶠ n in atTop, DifferentiableAt ℝ topLineProjection
      (horizontalHodgeSectionalMatrix (g n) (Y n) (x n)) := by
    filter_upwards [hmatrix.eventually hsmooth] with n hn
    exact hn.differentiableAt (by simp)
  apply h.congr'
  filter_upwards [hevent] with n hn
  exact (horizontalTopLineProjection_directional_derivative
    (g n) (Y n) (x n) (X n (x n)) hn).symm

end RicciFlow.VolumeDichotomy
