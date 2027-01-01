import Continuation.SignatureJacobianHessian.All
/-! Consumers checking the actual manifold Hessian, scalar operator, sign and degeneracies. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open Connection Curvature Riemannian Riemannian.VolumeComparison Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

-- The full mixed Hessian uses the original metric tensor contraction.
example (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    abstractHessian g (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹)
      p v w = (1 / 6 : ℝ) * metricRicciAt g p (vec2 v w) := by
  rw [abstractHessian_normalJacobian_inv_sqrt_centre]
  change (1 / 6 : ℝ) * ricciTensor g p v w = _
  rw [ricciTensor_eq_metricRicciAt]

-- The actual raw trivial-bundle Laplacian agrees with the scalar-curvature formula.
example (g : SmoothRiemannianMetric I M) (p : M) :
    rawBundleConnLap g (CovariantDerivative.trivial I M ℝ)
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p =
        (1 / 6 : ℝ) * metricScalarAt g p := by
  rw [rawBundleConnLap_trivial_eq_laplacian g
    ((contMDiffAt_normalJacobian_inv_sqrt_centre g p).of_le (by simp))]
  exact laplacian_normalJacobian_inv_sqrt_centre g p

-- Positive scalar curvature has the positive sign for this divergence-of-gradient convention.
example (g : SmoothRiemannianMetric I M) (p : M) (hp : 0 < metricScalarAt g p) :
    0 < Operator.laplacian (LeviCivita g) g
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p := by
  rw [laplacian_normalJacobian_inv_sqrt_centre]
  exact mul_pos (by norm_num) hp

-- Ricci-flatness removes the entire Hessian, not just its trace.
example (g : SmoothRiemannianMetric I M) (p : M) (hp : ricciTensor g p = 0) :
    abstractHessian g (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p =
      0 := by
  rw [abstractHessian_normalJacobian_inv_sqrt_centre, hp]
  ext v w
  change (1 / 6 : ℝ) * 0 = 0
  ring

-- Every C2 curve through the center has the same second derivative on its velocity;
-- there is no geodesic hypothesis.
example (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    let f := fun q => (Real.sqrt (normalJacobian g (γ t) (normalChartAt g (γ t) q)))⁻¹
    let v := mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)
    iteratedDeriv 2 (f ∘ γ) t = (1 / 6 : ℝ) * ricciTensor g (γ t) v v := by
  dsimp only
  have h := iteratedDeriv_two_eq_abstractHessian_add g
    ((contMDiffAt_normalJacobian_inv_sqrt_centre g (γ t)).of_le (by simp)) hγ
  dsimp only at h
  rw [mvfderiv_normalJacobian_inv_sqrt_centre, zero_apply, add_zero,
    abstractHessian_normalJacobian_inv_sqrt_centre] at h
  exact h

-- The full Hessian vanishes in dimension zero without a positive-dimension premise.
example [Subsingleton E] (g : SmoothRiemannianMetric I M) (p : M) :
    abstractHessian g (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p =
      0 := by
  rw [abstractHessian_normalJacobian_inv_sqrt_centre]
  have hr : ricciTensor g p = 0 := by
    ext v w
    have hv : v = 0 := @Subsingleton.elim E _ v 0
    simp only [hv, map_zero, zero_apply]
  rw [hr]
  ext v w
  change (1 / 6 : ℝ) * 0 = 0
  ring
