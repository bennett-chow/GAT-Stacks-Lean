import IndexTheory.Integration.TopFormIntegral
import IndexTheory.Integration.TopFormPullback
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering

/-! # Top-form integration under finite oriented smooth coverings -/
noncomputable section
open Bundle Manifold MeasureTheory Set Module
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  {n : ℕ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [I.Boundaryless] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem density_localPullMetric
    (g : SmoothRiemannianMetric I N) {p : M → N} (hp : IsLocalDiffeomorph I I ∞ p)
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation I N n)
    (hpos : ∀ x, Orientation.map (Fin n)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (p x)) (α : DifferentialForm I N n) (x : M) :
    topFormDensity (localPullMetric g p hp) oM
      (DifferentialForm.pullback p hp.contMDiff α) x = topFormDensity g oN α (p x) := by
  have hvol (y : M) :
      (metricVolumeFormAt g oN (p y)).compContinuousLinearMap (mfderiv I I p y) =
        metricVolumeFormAt (localPullMetric g p hp) oM y :=
    metricVolumeFormAt_map (localPullMetric g p hp) g oM oN y (p y)
      (hp.mfderivToContinuousLinearEquiv (by simp) y)
      (fun v w => (localPullMetric_inner g p hp y v w).symm) (hpos y)
  apply congrFun (topFormDensity_unique (localPullMetric g p hp) oM _ _ ?_) x
  intro y
  rw [DifferentialForm.pullback_apply, eq_topFormDensity_smul g oN α (p y), ← hvol y]
  ext v
  rfl

/-- The integral of a pulled-back top form is the number of sheets times its
integral downstairs. The map is the actual orientation-preserving smooth
covering, and the degree is the cardinality of every actual fiber. -/
theorem integralTopForm_pullback_finiteCover
    (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {p : M → N} (hp : IsLocalDiffeomorph I I ∞ p)
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation I N n)
    (hpos : ∀ x, Orientation.map (Fin n)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (p x)) (k : ℕ)
    (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    (α : DifferentialForm I N n) :
    integralTopForm q oM (DifferentialForm.pullback p hp.contMDiff α) =
      (k : ℝ) * integralTopForm g oN α := by
  rw [← integralTopForm_changeMetric q oM (localPullMetric g p hp)]
  unfold integralTopForm
  simp_rw [density_localPullMetric g hp oM oN hpos α]
  have hmap :
      (∫ y : N, topFormDensity g oN α y ∂Measure.map p
        (riemannianVolumeMeasure (I := I) (M := M) (localPullMetric g p hp))) =
      ∫ x : M, topFormDensity g oN α (p x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (localPullMetric g p hp) :=
    integral_map hp.contMDiff.continuous.measurable.aemeasurable
      (topFormDensity g oN α).property.continuous.aestronglyMeasurable
  rw [← hmap]
  rw [riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (localPullMetric g p hp) g hp rfl k hcard, integral_smul_measure]
  simp only [ENNReal.toReal_natCast, smul_eq_mul]

end IndexTheory
