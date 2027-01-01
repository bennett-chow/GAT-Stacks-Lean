import IndexTheory.Index.SpinMetricDiracSquare4

/-!
# Local spin Dirac square in charts on an arbitrary four-manifold

The scalar and tangent curvature come from the given manifold metric.
Coordinate spinors and the determinant one-form are local chart data; global
spin-c transition functions and analytic adjoints are separate constructions.
Chirality is the fixed model chirality; compatibility with a prescribed manifold
orientation is not included in this local construction.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature TwoFormRepresentation4
open scoped Manifold ContDiff Topology
open IndexTheory.CurvatureCoordinates4 (Coefficients matrix scalar)
set_option maxHeartbeats 1200000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- Tangent-frame directions expressed in an arbitrary manifold chart. -/
def chartMetricDirections4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (z : E4) (i : Fin 4) : E4 :=
  metricChartFrame g q a z (EuclideanSpace.single i 1)

/-- Actual Levi-Civita column coefficients along the inverse chart. -/
def chartMetricTangentConnection4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) :=
  metricParametrizedCartanFrameConnection g (fun z => q ((extChartAt I a).symm z))

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem metricCoframeBasis_apply4
    (g : SmoothRiemannianMetric I M) {x : M}
    (q : MetricTangentCoframe g x) (i : Fin 4) :
    metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q i =
      (q.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) := by
  simp [metricCoframeBasis, EuclideanSpace.basisFun_apply]

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem metricCoframeBasis_repr4
    (g : SmoothRiemannianMetric I M) {x : M}
    (q : MetricTangentCoframe g x) (v : TangentSpace I x) (i : Fin 4) :
    (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q).repr v i = (q.toContinuousLinearEquiv g v) i := rfl

private theorem chart_tangentCurvature_pairs (c : Coefficients) (p r : Fin 6) :
    SignatureCurvature4.tangentCurvature c (pairFirst p) (pairSecond p)
      (pairFirst r) (pairSecond r) = matrix c r p := by
  fin_cases p <;> fin_cases r <;>
    simp [SignatureCurvature4.tangentCurvature, SignatureCurvature4.curvatureTensor,
      skewMatrix, pairFirst, pairSecond]

/-- Actual inverse-chart curvature evaluates to the intrinsic metric curvature
coefficients in the orthonormal tangent frame. -/
theorem chartMetric_rotationCurvature
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a U) (p r : Fin 6) :
    rotationCoefficients (connectionFormCurvatureEnd (chartMetricTangentConnection4 g q a)
      z (chartMetricDirections4 g q a z (pairFirst p))
        (chartMetricDirections4 g q a z (pairSecond p))) r =
      matrix (MetricSignatureCurvature4.coefficients g ((extChartAt I a).symm z)
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q ((extChartAt I a).symm z)))) r p := by
  simp only [rotationCoefficients, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, realEndMatrix,
    chartMetricTangentConnection4, chartMetricDirections4]
  rw [metricParametrizedCartanFrameCurvature_eq_riemannOp g _
    (isOpen_metricChartFrameDomain a hU) (contMDiffOn_metricChartCoframe g q a hq) hz,
    mfderiv_inverseChart_metricChartFrame g q a hz.1,
    mfderiv_inverseChart_metricChartFrame g q a hz.1]
  have hm := congrArg (fun T : Matrix (Fin 4) (Fin 4) ℝ => T (pairFirst r) (pairSecond r))
    (MetricSignatureCurvature4.tangentCurvature_coefficients_eq_toMatrix
      g ((extChartAt I a).symm z) (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q ((extChartAt I a).symm z)))
      (metricCoframeBasis_inner (EuclideanSpace.basisFun (Fin 4) ℝ) g _)
        (pairFirst p) (pairSecond p))
  rw [chart_tangentCurvature_pairs, LinearMap.toMatrix_apply, metricCoframeBasis_repr4] at hm
  simpa only [metricCoframeBasis_apply4, ContinuousLinearMap.coe_coe] using hm.symm

/-- The first Cartan equation is supplied by actual Levi-Civita zero torsion
at every point of the chart, without any normal-coordinate condition. -/
theorem chartMetric_CartanTorsionFreeAt
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {z : E4} (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : E4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) :
    CartanTorsionFreeAt (chartMetricTangentConnection4 g q a)
      (chartMetricDirections4 g q a) z := by
  intro i j
  have h := metricChartFrame_torsionFree_matrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q a hz hq i j
  simpa only [frameTangentDerivative, chartMetricDirections4, chartMetricTangentConnection4,
    LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, realEndMatrix] using h

/-- Local spin connection induced by the intrinsic Levi-Civita connection and
an explicit determinant connection one-form in the coordinate domain. -/
def chartMetricSpinConnection4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (α : E4 → E4 →L[ℝ] ℂ) :=
  tangentSpinConnection (chartMetricTangentConnection4 g q a) α

/-- The spin Dirac expression in the manifold chart's actual metric frame. -/
def chartMetricDirac4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (α : E4 → E4 →L[ℝ] ℂ)
    (s : E4 → SpinorFiber) : E4 → SpinorFiber :=
  localFrameDirac (chartMetricSpinConnection4 g q a α) (chartMetricDirections4 g q a) s

/-- Negative metric trace of the local spin Hessian. No `L²` adjoint identity
is incorporated into this definition. -/
def chartMetricSpinLaplacian4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (α : E4 → E4 →L[ℝ] ℂ)
    (s : E4 → SpinorFiber) : E4 → SpinorFiber :=
  frameConnectionLaplacian (chartMetricTangentConnection4 g q a)
    (chartMetricSpinConnection4 g q a α) (chartMetricDirections4 g q a) s

/-- The local Dirac-square formula on an arbitrary smooth four-manifold,
with its actual scalar curvature. Only local frame and section regularity are
assumed; curvature, skewness and torsion conditions are derived. -/
theorem chartMetricDirac4_sq
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a U)
    {α : E4 → E4 →L[ℝ] ℂ} (hα : DifferentiableAt ℝ α z)
    {s : E4 → SpinorFiber} (hs : ContDiffAt ℝ 2 s z) :
    chartMetricDirac4 g q a α (chartMetricDirac4 g q a α s) z =
      chartMetricSpinLaplacian4 g q a α s z +
        matrixAction (-diracPotential (metricScalarAt g ((extChartAt I a).symm z))
          (determinantCurvatureCoordinates α (chartMetricDirections4 g q a) z)) (s z) := by
  have hqAt (u : E4) := ((hq u).contMDiffAt (hU.mem_nhds hz.2)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hqc := contMDiffOn_metricChartCoframe g q a hq
  have hD := isOpen_metricChartFrameDomain (I := I) a hU
  have hqChartAt (u : E4) := ((hqc u).contMDiffAt (hD.mem_nhds hz)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h := tangentSpinConnection_diracSquare_cartan
    ((contDiffAt_metricParametrizedCartanFrameConnection g _ hD hqc hz).differentiableAt
      (by simp)) hα hs
    (fun i => (contDiffAt_metricChartFrame_apply g q a hz.1 (EuclideanSpace.single i 1)
      ((hq (EuclideanSpace.single i 1)).contMDiffAt (hU.mem_nhds hz.2))).differentiableAt
        (by simp))
    (metricParametrizedCartanFrameConnection_mem_skewAdjoint g _ hqChartAt)
    (chartMetric_CartanTorsionFreeAt g q a hz.1 hqAt)
    (MetricSignatureCurvature4.coefficients g ((extChartAt I a).symm z)
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q ((extChartAt I a).symm z))))
    (fun r p => chartMetric_rotationCurvature g q a hU hq hz p r)
  rw [MetricSignatureCurvature4.scalar_coefficients g ((extChartAt I a).symm z)
    (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q ((extChartAt I a).symm z)))
    (metricCoframeBasis_inner (EuclideanSpace.basisFun (Fin 4) ℝ) g _)] at h
  exact h


/-- The intrinsic scalar term and determinant-curvature half-term, displayed
with the standard positive signs in the local Dirac square. -/
theorem chartMetricDirac4_sq_expanded
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a U)
    {α : E4 → E4 →L[ℝ] ℂ} (hα : DifferentiableAt ℝ α z)
    {s : E4 → SpinorFiber} (hs : ContDiffAt ℝ 2 s z) :
    chartMetricDirac4 g q a α (chartMetricDirac4 g q a α s) z =
      chartMetricSpinLaplacian4 g q a α s z +
        ((metricScalarAt g ((extChartAt I a).symm z) : ℂ) / 4) • s z +
          (1 / 2 : ℂ) • matrixAction (twoFormClifford
            (determinantCurvatureCoordinates α (chartMetricDirections4 g q a) z)) (s z) := by
  rw [chartMetricDirac4_sq g q a hU hq hz hα hs,
    matrixAction_neg_diracPotential, add_assoc]

/-- A prescribed orthonormal frame at a point extends to a local frame in
which the actual intrinsic Dirac-square identity holds throughout the chart
neighborhood. No global frame existence is assumed. -/
theorem exists_local_chartMetricDirac4_sq
    (g : SmoothRiemannianMetric I M) (a : M) (q₀ : MetricTangentCoframe g a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      q a = q₀ ∧ ∀ z ∈ metricChartFrameDomain (I := I) a U,
        ∀ (α : E4 → E4 →L[ℝ] ℂ), DifferentiableAt ℝ α z →
        ∀ (s : E4 → SpinorFiber), ContDiffAt ℝ 2 s z →
          chartMetricDirac4 g q a α (chartMetricDirac4 g q a α s) z =
            chartMetricSpinLaplacian4 g q a α s z +
              matrixAction (-diracPotential (metricScalarAt g ((extChartAt I a).symm z))
                (determinantCurvatureCoordinates α (chartMetricDirections4 g q a) z)) (s z) := by
  obtain ⟨U, hU, ha, q, hq₀, hq⟩ := exists_local_metricCoframe g a q₀
  exact ⟨U, hU, ha, q, hq₀, fun z hz α hα s hs =>
    chartMetricDirac4_sq g q a hU hq hz hα hs⟩

/-- The actual coordinate frame is a basis at every point of the chart. -/
def chartMetricBasis4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) (z : E4)
    (hz : z ∈ (extChartAt I a).target) : Module.Basis (Fin 4) ℝ E4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (metricChartFrameEquiv g q a z hz).toLinearEquiv

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem chartMetricBasis4_apply (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) (i : Fin 4) :
    chartMetricBasis4 g q a z hz i = chartMetricDirections4 g q a z i := by
  simp [chartMetricBasis4, chartMetricDirections4, EuclideanSpace.basisFun_apply]

/-- The chiral symbol in any genuine metric chart is invertible on each
nonzero real cotangent direction. -/
def chartMetricChiralSymbolEquiv4 (g : SmoothRiemannianMetric I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) (ξ : E4 →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    positiveSpinors ≃ₗ[ℂ] negativeSpinors :=
  frameChiralSymbolEquiv (chartMetricBasis4 g q a z hz) ξ hξ

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
/-- The invertible frame symbol is the genuine Leibniz symbol of this local
Dirac expression. Only differentiability of the scalar and spinor is needed. -/
theorem chartMetricDirac4_leibniz_real
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (α : E4 → E4 →L[ℝ] ℂ) {z : E4}
    (hz : z ∈ (extChartAt I a).target) {f : E4 → ℝ}
    (hf : DifferentiableAt ℝ f z) {s : E4 → SpinorFiber}
    (hs : DifferentiableAt ℝ s z) :
    chartMetricDirac4 g q a α (fun y => f y • s y) z =
      f z • chartMetricDirac4 g q a α s z +
        frameCliffordSymbol (chartMetricBasis4 g q a z hz) (fderiv ℝ f z) (s z) :=
  localFrameDirac_leibniz_real _ _ _ (fun i => (chartMetricBasis4_apply g q a hz i).symm) hf hs

end
end IndexTheory.Index.Spin4
