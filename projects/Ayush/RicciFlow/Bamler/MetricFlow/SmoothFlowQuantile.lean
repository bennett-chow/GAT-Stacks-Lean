/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowRicciNonneg
import RicciFlow.Analysis.Heat.StaticSemigroupSmoothing

/-!
# Smoothness of the Gaussian quantile and the quantile regularity contract

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
Property (6), static case. The quantile regularity contract `StaticPhiQuantileRegularity g` of
`SmoothFlowRicciNonneg` asks that `x ↦ Φ⁻¹(∫ Φ(f) dν_{x,t;s})` be `C¹` for continuous `f` and
`s < t`. This file proves it.

- `contDiff_gaussianProfile`: the profile `Φ` is smooth, with derivative
  `(4π)^{-1/2} e^{-z²/4}`.
- The quantile has derivative `1 / Φ'(Φ⁻¹(p))` on `(0, 1)` (`Bamler.hasDerivAt_gaussianQuantileReal`
  of `GaussianQuantileCalculus`, the inverse function theorem in dimension one).
- `contDiffOn_gaussianQuantileReal`: the quantile is smooth on `(0, 1)`. The proof bootstraps
  through `(Φ⁻¹)' = ψ ∘ Φ⁻¹` with `ψ` smooth.
- `contMDiff_gaussianQuantileReal_comp`: composing with a smooth `(0, 1)`-valued function stays
  smooth.
- `staticPhiQuantileRegularity`: the contract holds on every compact connected boundaryless
  manifold. Positive-time smoothing comes from `contMDiff_integral_staticHeatKernel`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

/-- The Gaussian density is smooth. -/
theorem contDiff_gaussianDensity : ContDiff ℝ ∞ gaussianDensity := by
  unfold gaussianDensity
  fun_prop

/-- The derivative of the profile is the Gaussian density. -/
theorem deriv_gaussianProfile : deriv gaussianProfile = gaussianDensity :=
  funext fun z => (hasDerivAt_gaussianProfile z).deriv

/-- The Gaussian profile is smooth. -/
theorem contDiff_gaussianProfile : ContDiff ℝ ∞ gaussianProfile := by
  rw [contDiff_infty_iff_deriv, deriv_gaussianProfile]
  exact ⟨fun z => (hasDerivAt_gaussianProfile z).differentiableAt, contDiff_gaussianDensity⟩

/-- The reciprocal of the Gaussian density, the derivative of the quantile in profile
coordinates. -/
def quantileSlope (z : ℝ) : ℝ := (gaussianDensity z)⁻¹

/-- The reciprocal density is smooth. -/
theorem contDiff_quantileSlope : ContDiff ℝ ∞ quantileSlope :=
  contDiff_gaussianDensity.inv fun z => (gaussianDensity_pos z).ne'

/-- The derivative of the quantile on `(0, 1)`. -/
theorem deriv_gaussianQuantileReal {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    deriv gaussianQuantileReal p = quantileSlope (gaussianQuantileReal p) :=
  (hasDerivAt_gaussianQuantileReal hp).deriv

/-- **The quantile is smooth on `(0, 1)`.** -/
theorem contDiffOn_gaussianQuantileReal :
    ContDiffOn ℝ ∞ gaussianQuantileReal (Ioo (0 : ℝ) 1) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr continuousOn_gaussianQuantileReal
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun p hp =>
      (hasDerivAt_gaussianQuantileReal hp).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    exact ((contDiff_quantileSlope.of_le (by simp)).comp_contDiffOn ih).congr
      fun p hp => deriv_gaussianQuantileReal hp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
/-- The quantile of a smooth function with values in `(0, 1)` is smooth. -/
theorem contMDiff_gaussianQuantileReal_comp {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) ∞ U) (hmem : ∀ x, U x ∈ Ioo (0 : ℝ) 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => gaussianQuantileReal (U x) := fun x =>
  (contDiffOn_gaussianQuantileReal.contDiffAt
    (Ioo_mem_nhds (hmem x).1 (hmem x).2)).comp_contMDiffAt (hU x)

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

omit [ConnectedSpace M] in
/-- The static `Φ`-evolution of continuous data is smooth in space at positive times. -/
theorem contMDiff_staticPhiEvolution (g : SmoothRiemannianMetric I M) (s : ℝ) {f : M → ℝ}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (staticPhiEvolution g s f r) :=
  contMDiff_integral_staticHeatKernel g (by linarith) (continuous_gaussianProfile.comp hf)

/-- The static `Φ`-evolution of continuous data in quantile coordinates is smooth in space at
positive times. -/
theorem contMDiff_quantile_staticPhiEvolution (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => gaussianQuantileReal (staticPhiEvolution g s f r x) :=
  contMDiff_gaussianQuantileReal_comp (contMDiff_staticPhiEvolution g s hf hr)
    (staticPhiEvolution_mem_Ioo g s hf r)

/-- **The quantile regularity contract holds.** On a compact connected boundaryless manifold,
`StaticPhiQuantileRegularity g` is a theorem. -/
theorem staticPhiQuantileRegularity (g : SmoothRiemannianMetric I M) :
    StaticPhiQuantileRegularity g := fun s t hst f hf =>
  (contMDiff_quantile_staticPhiEvolution g s hf (sub_pos.mpr hst)).of_le (by simp)

end Bamler.SmoothFlow

end
