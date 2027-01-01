import Continuation.SignaturePontryaginCoordinates.CurvatureTrace
import Continuation.SignatureMetricHodge.All

/-! The original Pontryagin form as an explicit multiple of the original metric volume. -/

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- In any positive orthonormal basis, the original Pontryagin form is the Hodge curvature
trace divided by `4π²`, times the original metric volume form. -/
theorem pontryaginFormAt_eq_hodge_trace_smul_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    pontryaginFormAt g x =
      (Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x b) *
        matrix (coefficients g x b))) / (4 * Real.pi ^ 2)) • metricVolumeFormAt g o x := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(pontryaginFormAt g x).toAlternatingMap.eq_smul_basis_det b]
  change pontryaginFormAt g x b • b.det =
    (_ : ℝ) • (metricVolumeFormAt g o x).toAlternatingMap
  rw [(metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b]
  change pontryaginFormAt g x b • b.det = (_ : ℝ) • (metricVolumeFormAt g o x b • b.det)
  rw [pontryaginFormAt_apply_basis_eq_hodge_trace g x b hON,
    metricVolumeFormAt_apply_basis g o x b hON hpos, one_smul]

open scoped Matrix.Norms.Frobenius in
/-- The original Pontryagin form has the normalized Weyl-block difference as coefficient. -/
theorem pontryaginFormAt_eq_weyl_norm_smul_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    pontryaginFormAt g x =
      ((‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) / (4 * Real.pi ^ 2)) •
        metricVolumeFormAt g o x := by
  rw [pontryaginFormAt_eq_hodge_trace_smul_volume g o x b hON hpos,
    trace_hodgeStar_matrix_sq_eq_weyl_norm]

/-- The geometric Hodge curvature trace is independent of the chosen positive orthonormal basis. -/
theorem MetricCurvature4.hodgeTrace_frame_independent
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hbp : b.orientation = o.orientation x) (hcp : c.orientation = o.orientation x) :
    Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x b) *
      matrix (coefficients g x b))) =
    Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x c) *
      matrix (coefficients g x c))) := by
  have h := congrArg (fun α => α b)
    ((pontryaginFormAt_eq_hodge_trace_smul_volume g o x b hb hbp).symm.trans
      (pontryaginFormAt_eq_hodge_trace_smul_volume g o x c hc hcp))
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    metricVolumeFormAt_apply_basis g o x b hb hbp, mul_one] at h
  exact (div_left_inj' (by positivity : (4 : ℝ) * Real.pi ^ 2 ≠ 0)).mp h

/-- Reversing the orientation of an orthonormal basis reverses the Hodge curvature trace. -/
theorem MetricCurvature4.hodgeTrace_frame_opposite
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hbp : b.orientation = o.orientation x) (hcp : c.orientation = o.opposite.orientation x) :
    Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x b) *
      matrix (coefficients g x b))) =
    -Matrix.trace (hodgeStarMatrix * (matrix (coefficients g x c) *
      matrix (coefficients g x c))) := by
  have h := congrArg (fun α => α b)
    ((pontryaginFormAt_eq_hodge_trace_smul_volume g o x b hb hbp).symm.trans
      (pontryaginFormAt_eq_hodge_trace_smul_volume g o.opposite x c hc hcp))
  simp only [metricVolumeFormAt_opposite, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul,
    metricVolumeFormAt_apply_basis g o x b hb hbp, mul_one, mul_neg_one] at h
  apply (div_left_inj' (by positivity : (4 : ℝ) * Real.pi ^ 2 ≠ 0)).mp
  rw [neg_div]
  exact h

end IndexTheory
