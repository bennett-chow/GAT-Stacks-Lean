/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.LocalPullCompactness
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # A complete worldline image exhausts its connected target slice

This is the metric first-exit step. The map is an actual injective local
diffeomorphism and the complete metric is its actual pullback.
-/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [ConnectedSpace N]

/-- A nonempty injective local diffeomorphism with complete actual pullback metric
onto a connected slice is surjective. Compact pullback balls capture target balls. -/
theorem worldline_surjective_of_complete_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (φ : M → N)
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hinj : Function.Injective φ)
    (p : M) (hc : RiemannianMetricComplete (localPullMetric g φ hφ)) :
    Function.Surjective φ := by
  intro y
  let r := (riemannianEDistOf g (φ p) y).toReal + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hcpt := RiemannianMetricComplete.closedEBall_isCompact hc p (r+1)
  have himage := image_riemannianBallOf_localPullMetric g φ hφ hinj p hr
    (show r < r+1 by linarith) hcpt
  have hy : y ∈ riemannianBallOf g (φ p) r := by
    change riemannianEDistOf g (φ p) y < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g (φ p) y)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp only [r]; linarith)
  rw [← himage] at hy
  obtain ⟨z,_,hz⟩ := hy
  exact ⟨z,hz⟩

/-- Uniform lower equivalence with a complete initial slice makes a genuine
worldline map onto the entire connected later slice. -/
theorem worldline_surjective_of_complete_lower_bound
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (φ : M → N)
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hinj : Function.Injective φ)
    (p : M) (hc : RiemannianMetricComplete g₀) {c : ℝ} (hpos : 0 < c)
    (hlower : ∀ x v, c * g₀.inner x v v ≤
      g.inner (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v)) : Function.Surjective φ := by
  apply worldline_surjective_of_complete_pullback g φ hφ hinj p
  apply RiemannianMetricComplete.of_lower hc hpos
  intro x v
  rw [localPullMetric_inner]
  exact hlower x v

end RicciFlow.VolumeDichotomy
