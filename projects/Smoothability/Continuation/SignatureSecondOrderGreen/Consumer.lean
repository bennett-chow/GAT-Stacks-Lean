import Continuation.SignatureSecondOrderGreen.All

/-! The original rough Laplacian has nonpositive energy; a harmonic tensor has zero energy. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (g : SmoothRiemannianMetric I M) {s : ℕ} (A : Tensor0SField ∞ s (I := I) (M := M)) :
    (∫ x, inner0S g x s (roughLap0SField g A x) (A x) ∂riemannianVolumeMeasure I M g) ≤ 0 := by
  have h := integral_inner0S_metricNabla0S_eq_neg g A A
  have hp : 0 ≤ ∫ x, normSq0S g x (s + 1) (metricNabla0S g A x)
      ∂riemannianVolumeMeasure I M g :=
    integral_nonneg fun x => normSq0S_nonneg g x (s + 1) (metricNabla0S g A x)
  change 0 ≤ ∫ x, inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g A x)
    ∂riemannianVolumeMeasure I M g at hp
  linarith

example (g : SmoothRiemannianMetric I M) {s : ℕ} (A : Tensor0SField ∞ s (I := I) (M := M))
    (hA : ∀ x, roughLap0SField g A x = 0) :
    (∫ x, normSq0S g x (s + 1) (metricNabla0S g A x) ∂riemannianVolumeMeasure I M g) = 0 := by
  have h := integral_inner0S_metricNabla0S_eq_neg g A A
  have hz (x : M) : inner0S g x s (roughLap0SField g A x) (A x) = 0 := by
    rw [hA]
    have hh := inner0S_add_left g x s (0 : Tensor0SSpace s I x) 0 (A x)
    rw [add_zero] at hh
    linarith
  change (∫ x, inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g A x)
    ∂riemannianVolumeMeasure I M g) = 0
  simpa only [hz, integral_zero, neg_zero] using h
