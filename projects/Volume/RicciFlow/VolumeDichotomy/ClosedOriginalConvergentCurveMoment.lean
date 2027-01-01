/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianCurveMoment
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform

/-! # Actual convergent-pole moving-curve moments with entropy discharged -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Curvature
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology
attribute [local instance] borelOf
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- For actual original poles converging on the prescribed comparison to a
strict-past point, one coefficient and one row tail control every positive age
at most 1/4 and every genuine backward curve of bounded scalar-plus-kinetic
energy. The original presentation supplies the entropy floor; no scalar,
Gaussian, potential-action or independent Nash bound is assumed. -/
theorem exists_original_convergent_curve_first_moment_bound
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : 2 ≤ Module.finrank ℝ E) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (_root_.Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (hpast : ((X none).time : ℝ) < h) (C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ ℓ ∈ Ioc (0 : ℝ) (1 / 4),
      ∀ (γ : ℝ → N), Continuous γ → γ 0 = (X (some k)).point.val →
      ∀ (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r)),
      (∀ r ∈ Ico 0 ℓ,
        HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (v r))) →
      (∀ r ∈ Ioo 0 ℓ,
        metricScalarAt (P.metric k ((X (some k)).time - r)) (γ r) +
          (P.metric k ((X (some k)).time - r)).inner (γ r) (v r) (v r) ≤ C) →
      (∫⁻ y, riemannianEDistOf (P.metric k ((X (some k)).time - ℓ)) (γ ℓ) y
        ∂conjugateKernelMeasure (P.metric k) (P.originalKernel k)
          (X (some k)).time (X (some k)).point.val ((X (some k)).time - ℓ)) ≤
        ENNReal.ofReal (D * Real.sqrt ℓ) := by
  obtain ⟨Y, _, hN⟩ := P.exists_original_convergent_row_small_age_nash_floor
    full hH hterminal X hX hpast
  let D₀ := Real.sqrt (64 * max 0
    (Real.log (coarsePairGaussianCoefficient (Module.finrank ℝ E)
      ((Module.finrank ℝ E : ℝ) / 2)) + max C 0 * (1 / 4) / 3 + Y +
      (Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi)))
  refine ⟨D₀ + 1, by dsimp only [D₀]; positivity, ?_⟩
  have htime := hX.1.eventually (Ioi_mem_nhds (show ((X none).time : ℝ) - 1 <
      (X none).time by linarith))
  filter_upwards [original_eventually_curve_first_moment_on_bounded_window P hdim
    (2 - ((X none).time : ℝ)), hN, htime] with k hcurve hNk hTk
  intro ℓ hℓ γ hcγ hγ₀ v hγ henergy
  have hρpos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ.1
  have hρle : Real.sqrt ℓ ≤ 1 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [hℓ.2]⟩
  have hNk' := hNk (Real.sqrt ℓ) ⟨hρpos, hρle⟩
  rw [Real.sq_sqrt hℓ.1.le] at hNk'
  change -Y ≤ pointedNashEntropy (P.metric k) (P.originalKernel k)
    ((X (some k)).time - ℓ) (X (some k)).time (X (some k)).point.val at hNk'
  have hTle : ((X (some k)).time : ℝ) ≤ h := (X (some k)).time.property.2
  have hbound := hcurve (X (some k)).time ℓ C (1 / 4) Y hℓ.1
    (by linarith only [hTk, hℓ.2]) hTle hℓ.2 (X (some k)).point.val
    γ hcγ hγ₀ v hγ henergy hNk'
  apply hbound.trans
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith : D₀ ≤ D₀ + 1) (Real.sqrt_nonneg ℓ))

end RicciFlow.VolumeDichotomy
