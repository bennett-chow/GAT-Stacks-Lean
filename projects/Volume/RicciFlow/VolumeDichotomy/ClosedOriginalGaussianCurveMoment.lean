/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianCurvePastBuffer

/-! # Uniform actual original-row moving-curve first moments on bounded windows -/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
  _root_.Bamler.SmoothFlow
open scoped Manifold ContDiff
attribute [local instance] borelOf
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- The eventual original-row threshold is chosen before all physical poles,
ages and genuine moving curves in a fixed source window. The bound needs only
the actual curve energy and actual pointed Nash floor; neither a scalar floor
nor a Gaussian envelope is supplied by the caller. -/
theorem original_eventually_curve_first_moment_on_bounded_window
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : 2 ≤ Module.finrank ℝ E) (A : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ T ℓ C H₀ Y : ℝ,
      0 < ℓ → -A ≤ T - ℓ → T ≤ h → ℓ ≤ H₀ →
      ∀ (p : N) (γ : ℝ → N), Continuous γ → γ 0 = p →
      ∀ (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r)),
      (∀ r ∈ Ico 0 ℓ,
        HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (v r))) →
      (∀ r ∈ Ioo 0 ℓ,
        metricScalarAt (P.metric k (T - r)) (γ r) +
          (P.metric k (T - r)).inner (γ r) (v r) (v r) ≤ C) →
      -Y ≤ pointedNashEntropy (P.metric k) (P.originalKernel k) (T - ℓ) T p →
      (∫⁻ y, riemannianEDistOf (P.metric k (T - ℓ)) (γ ℓ) y
        ∂conjugateKernelMeasure (P.metric k) (P.originalKernel k) T p (T - ℓ)) ≤
        ENNReal.ofReal (Real.sqrt (64 * max 0
          (Real.log (coarsePairGaussianCoefficient (Module.finrank ℝ E)
              ((Module.finrank ℝ E : ℝ) / 2)) +
            max C 0 * H₀ / 3 + Y + (Module.finrank ℝ E : ℝ) / 2 +
            (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))) * Real.sqrt ℓ) := by
  have hdeep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto
  filter_upwards [hdeep.eventually (Filter.eventually_ge_atTop (h + 2 * A))] with k hk
  change h + 2 * A ≤ (P.depth k : ℝ) at hk
  intro T ℓ C H₀ Y hℓ hs hT hH p γ hcγ hγ₀ v hγ henergy hN
  have hwarm : 2 * ℓ ≤ T - (-((P.depth k : ℝ) + 1)) := by linarith
  have hℓdom : ℓ ∈ Ioc 0 (T - (-((P.depth k : ℝ) + 1))) := by
    constructor
    · exact hℓ
    · linarith
  exact closedRicciKernel_curve_first_moment_le_of_past_buffer (P.ricciFlow k) hdim
    (P.originalKernel_on_slab k) hℓdom hH hT p γ hcγ hγ₀ v hγ henergy hwarm hN

end RicciFlow.VolumeDichotomy
