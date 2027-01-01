/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashBlowupGaussianAt

/-! # The local Nash form of the chart Gaussian asymptotics (generic, setting-free)

The shared chart-level Gaussian statement for Lanes B and C (agreed 2026-11-29). It is the
`(S, ∫_S f ≥ m/2 - η)` form of `ChartKernelGaussianAsymptoticsStatement`
(`LimitNashBlowupGaussianAt.lean`), with `S` the ball `B_{g_{t-τ}}(p, R √τ)` and
`f = -log v_{t-τ} - (m/2) log(4πτ)`, the Nash potential at scale `τ = r²`. It mentions no metric
flow and no limit. Consumers bridge to it from their setting through a regular chart:
B's `NashLocalGaussianStatement'` (`NashLowerBound.lean`) and C's blow-up step.

Owner of the statement and its proof: Lane C. The intended proof
(`chartKernelNashLocal_of_asymptotics`, to be added) is a corollary of
`ChartKernelGaussianAsymptoticsStatement`: choose `R ≥ D(η/3)` with
`gaussTruncMoment m R ≥ m/2 - η/3` (`exists_gaussTruncMoment_ge`); the concentration hypothesis
gives `ν(S) ≥ 1 - η/3`, so `ν(Sᶜ) ≤ η` by mass `≤ 1`; the pointwise bound with `ε = η/3` gives
`f ≥ d²/(4τ) - η/3` on `S`, and the moment bound gives `∫_S d²/(4τ) ≥ gaussTruncMoment m R - η/3`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Generic local Nash form of the small-time Gaussian asymptotics.** Hypotheses exactly those
of `ChartKernelGaussianAsymptoticsStatement`: an `m`-dimensional smooth Ricci flow `g` on a
neighbourhood `J` of `t`, a nonnegative conjugate heat solution `v` before `t` with mass `≤ 1`,
concentrating at `p` at the parabolic rate. Conclusion: for every `η > 0` there are `R > 0` and
`τ₁ > 0` such that for EVERY `τ ∈ (0, τ₁)`, the ball `S = B_{g_{t-τ}}(p, R √τ)` has
`ν_{t-τ}(Sᶜ) ≤ η` and `∫_S (-log v_{t-τ} - (m/2) log(4πτ)) dν_{t-τ} ≥ m/2 - η`, where
`ν_s = densityMeasure g v s`.

*Why true.* See the module docstring: a corollary of `ChartKernelGaussianAsymptoticsStatement`
and `exists_gaussTruncMoment_ge`. Non-vacuous: flat `ℝ^m` with the Gaussian kernel. -/
def ChartKernelNashLocalStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      densityMeasure g v (t - τ) (riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ))ᶜ
          ≤ ENNReal.ofReal η ∧
      (m : ℝ) / 2 - η ≤ ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
        (-Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ))
          ∂densityMeasure g v (t - τ)

end RicciFlow.Bamler.Structure
