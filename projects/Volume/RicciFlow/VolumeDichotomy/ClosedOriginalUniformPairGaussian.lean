/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPastBuffer

/-! # Verification-only application to the original assigned closed rows -/
noncomputable section
open Set DifferentialGeometry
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
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- On every fixed physical source window, the original closed approximants
satisfy the dimension-only pair Gaussian eventually, uniformly over all
physical times and poles in that window. No row-dependent scalar deficit or
Gaussian starting coefficient is an input. -/
theorem original_eventually_pair_gaussian_on_bounded_window
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : 2 ≤ Module.finrank ℝ E) (A : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s t : ℝ, -A ≤ s → s < t → t ≤ h →
      ∀ x y₁ y₂ : N,
      P.originalKernel k x t y₁ s * P.originalKernel k x t y₂ s ≤
        coarsePairGaussianCoefficient (Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-2 * pointedNashEntropy (P.metric k) (P.originalKernel k) s t x) *
          (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
          Real.exp (-(riemannianEDistOf (P.metric k s) y₁ y₂).toReal ^ 2 /
            (64 * (t - s))) := by
  have hdeep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto
  filter_upwards [hdeep.eventually (Filter.eventually_ge_atTop (h + 2 * A))] with k hk
  change h + 2 * A ≤ (P.depth k : ℝ) at hk
  intro s t hs hst hth x y₁ y₂
  have hwarm : t - s ≤ s - (-((P.depth k : ℝ) + 1)) := by linarith
  exact closedRicciKernel_pair_le_entropy_scaled_gaussian_of_past_buffer (P.ricciFlow k)
    (P.originalKernel_on_slab k) hdim hst hth hwarm x y₁ y₂

end RicciFlow.VolumeDichotomy
