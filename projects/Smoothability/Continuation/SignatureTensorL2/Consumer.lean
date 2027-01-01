import Continuation.SignatureTensorL2.All

/-! Consumers for actual completion norms, original integral Cauchy--Schwarz and faithfulness. -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature IndexTheory.Analysis
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

example [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    |∫ x, tensorInnerPointwise g r s x (S.toFun x) (T.toFun x)
        ∂riemannianVolumeMeasure I M g| ≤
      ‖(S : TensorL2 r s g)‖ * ‖(T : TensorL2 r s g)‖ := by
  simpa only [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def, tensorL2Inner] using
    (abs_real_inner_le_norm (S : TensorL2 r s g) (T : TensorL2 r s g))

example [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) : ‖(S : TensorL2 r s g)‖ = 0 ↔ S = 0 := by
  constructor
  · intro h
    apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq S 0
    rw [SmoothCcTensor.toL2_apply, map_zero]
    exact norm_eq_zero.mp h
  · rintro rfl
    simp

example [CompactSpace M] (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (h : ∀ x, (twoFormMetricData g x).inner (α x) (α x) ≤ A * t ^ 8) :
    ‖(smoothFormToTensor g α : TensorL2 0 2 g)‖ ≤
      Real.sqrt (A * (riemannianVolumeMeasure I M g univ).toReal) * t ^ 4 := by
  have he := norm_sq_smoothFormToTensor_coe_le g α (A * t ^ 8) h
  have hv : 0 ≤ (riemannianVolumeMeasure I M g univ).toReal := ENNReal.toReal_nonneg
  have hs : (Real.sqrt (A * (riemannianVolumeMeasure I M g univ).toReal) * t ^ 4) ^ 2 =
      A * t ^ 8 * (riemannianVolumeMeasure I M g univ).toReal := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hv)]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg ht 4))).mp
    (he.trans_eq hs.symm)
