import IndexTheory.Integration.TopFormIntegral
import IndexTheory.Integration.TopFormPullback
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Change of variables for top-form integrals on boundaryless manifolds -/

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure MeasureTheory Set

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Nontrivial F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {n : ℕ} (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric J N)
  (Φ : M ≃ₘ⟮I, J⟯ N)
  (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation J N n)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- An orientation-preserving diffeomorphism preserves the integral of a top
form, independently of the two auxiliary metrics. -/
theorem integralTopForm_pullback (hΦ : Φ.preservesOrientation oM oN)
    (α : DifferentialForm J N n) :
    integralTopForm q oM (DifferentialForm.pullback Φ Φ.contMDiff α) =
      integralTopForm g oN α := by
  rw [← integralTopForm_changeMetric q oM (Diffeomorph.pullbackMetricCross g Φ)]
  unfold integralTopForm
  rw [riemannianVolumeMeasure_pullback_cross]
  have he : MeasurableEmbedding (Φ.symm : N → M) :=
    Φ.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [he.integral_map]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [topFormDensity_pullback g Φ oM oN hΦ, Φ.apply_symm_apply]

/-- Orientation reversal changes the sign in the change-of-variables formula. -/
theorem integralTopForm_pullback_of_reversesOrientation
    (hΦ : Φ.preservesOrientation oM oN.opposite) (α : DifferentialForm J N n) :
    integralTopForm q oM (DifferentialForm.pullback Φ Φ.contMDiff α) =
      -integralTopForm g oN α := by
  rw [integralTopForm_pullback q g Φ oM oN.opposite hΦ, integralTopForm_opposite]

/-- The same formula holds over a measurable subset and its actual image. -/
theorem integralTopFormOn_pullback (hΦ : Φ.preservesOrientation oM oN)
    (α : DifferentialForm J N n) {s : Set M} (hs : MeasurableSet s) :
    integralTopFormOn q oM (DifferentialForm.pullback Φ Φ.contMDiff α) s =
      integralTopFormOn g oN α (Φ '' s) := by
  rw [← integralTopFormOn_changeMetric q oM (Diffeomorph.pullbackMetricCross g Φ) _ hs]
  unfold integralTopFormOn
  rw [riemannianVolumeMeasure_pullback_cross]
  have he : MeasurableEmbedding (Φ.symm : N → M) :=
    Φ.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [he.setIntegral_map]
  have hs' : (Φ.symm : N → M) ⁻¹' s = Φ '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [hs']
  apply integral_congr_ae
  filter_upwards [] with y
  rw [topFormDensity_pullback g Φ oM oN hΦ, Φ.apply_symm_apply]

theorem integrable_topFormDensity_pullback (hΦ : Φ.preservesOrientation oM oN)
    (α : DifferentialForm J N n) :
    Integrable (topFormDensity q oM (DifferentialForm.pullback Φ Φ.contMDiff α))
        (riemannianVolumeMeasure (I := I) (M := M) q) ↔
      Integrable (topFormDensity g oN α)
        (riemannianVolumeMeasure (I := J) (M := N) g) := by
  rw [← integrable_topFormDensity_changeMetric q oM (Diffeomorph.pullbackMetricCross g Φ)]
  rw [riemannianVolumeMeasure_pullback_cross]
  have he : MeasurableEmbedding (Φ.symm : N → M) :=
    Φ.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [he.integrable_map_iff]
  apply integrable_congr
  filter_upwards [] with y
  simp only [Function.comp_apply, topFormDensity_pullback g Φ oM oN hΦ,
    Φ.apply_symm_apply]

end IndexTheory
