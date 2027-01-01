import Continuation.SignatureAlternatingL2.All

/-! Consumers for the original alternating range, orthogonality and residual scaling. -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature IndexTheory.Analysis
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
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

example [CompactSpace M] (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (h : ∀ x, (twoFormMetricData g x).inner (α x) (α x) ≤ A * t ^ 8) :
    ‖smoothFormToAlternatingL2 g 2 α‖ ≤
      Real.sqrt (A * (riemannianVolumeMeasure I M g univ).toReal) * t ^ 4 := by
  have he := norm_sq_smoothFormToAlternatingL2_le g α (A * t ^ 8) h
  have hv : 0 ≤ (riemannianVolumeMeasure I M g univ).toReal := ENNReal.toReal_nonneg
  have hs : (Real.sqrt (A * (riemannianVolumeMeasure I M g univ).toReal) * t ^ 4) ^ 2 =
      A * t ^ 8 * (riemannianVolumeMeasure I M g univ).toReal := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hv)]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg ht 4))).mp
    (he.trans_eq hs.symm)

example [CompactSpace M] (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) : ‖smoothFormToAlternatingL2 g k α‖ = 0 ↔ α = 0 := by
  rw [norm_eq_zero, ← map_zero (smoothFormToAlternatingL2 g k)]
  exact (smoothFormToAlternatingL2_injective g k).eq_iff

example [CompactSpace M] (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u v : TensorL2 0 k g) :
    ⟪tensorL2AlternatingProjection g k u, v - tensorL2AlternatingProjection g k v⟫_ℝ = 0 := by
  have hs := ContinuousLinearMap.isSymmetric_of_isIdempotentElem_of_norm_le
    (tensorL2AlternatingProjection_isStarProjection g k).isIdempotentElem
    (tensorL2AlternatingProjection_opNorm_le_one g k)
  calc
    _ = ⟪u, tensorL2AlternatingProjection g k
        (v - tensorL2AlternatingProjection g k v)⟫_ℝ := hs u _
    _ = 0 := by rw [map_sub, tensorL2AlternatingProjection_idem, sub_self, inner_zero_right]
