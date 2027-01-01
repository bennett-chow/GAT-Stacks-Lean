import Continuation.SignatureMetricHodge.All

/-! The original metric-volume square is the actual Gram determinant in every dimension. -/
noncomputable section
open Bundle DifferentialGeometry Module
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The square of original oriented metric volume is the Gram determinant,
including dependent families and dimension zero. -/
theorem metricVolumeFormAt_sq {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (v : Fin n → TangentSpace I x) :
    (metricVolumeFormAt g o x v) ^ 2 = Matrix.det (fun i j => g.inner x (v i) (v j)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = n) := ⟨o.dimension_eq⟩
  have h := congrArg (fun t : ℝ => t ^ 2)
    ((o.orientation x).abs_volumeForm_apply_eq_sqrt_det_gram v)
  rw [sq_abs, Real.sq_sqrt (Matrix.posSemidef_gram ℝ v).det_nonneg] at h
  change ((metricVolumeFormAt g o x).toAlternatingMap v) ^ 2 = _
  rw [metricVolumeFormAt_toAlternatingMap]
  exact h

/-- Original top-dimensional metric volume is nonzero exactly on independent families. -/
theorem metricVolumeFormAt_ne_zero_iff_linearIndependent {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (v : Fin n → TangentSpace I x) :
    metricVolumeFormAt g o x v ≠ 0 ↔ LinearIndependent ℝ v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent]
  change metricVolumeFormAt g o x v ≠ 0 ↔
    Matrix.det (fun i j => g.inner x (v i) (v j)) ≠ 0
  rw [← metricVolumeFormAt_sq g o x v]
  constructor
  · exact pow_ne_zero 2
  · intro h hz
    apply h
    rw [hz, zero_pow (by decide)]

end IndexTheory
