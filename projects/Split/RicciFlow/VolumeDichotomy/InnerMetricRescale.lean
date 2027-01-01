/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerMetricConvergence

/-! # Fixed outer rescaling of the genuine inner metric jets

The outer scale and canonical gauge are fixed before the inner index tends to
infinity. Pullback naturality and constant metric scaling transport every
covariant spatial derivative, uniformly on the reparameterized time window.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
/-- Genuine covariant metric-jet convergence is preserved by a fixed smooth
spatial gauge, fixed positive metric scale, and arbitrary time reparameterization
whose requested window lies in the old comparison window. -/
theorem metric_window_convergence_fixed_pullback_scale
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (Gmin : ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    {a b : ℝ}
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K p (G j t) (Gmin t) R < ε)
    (D : M ≃ₘ⟮I, I⟯ M) {c : ℝ} (hc : 0 < c)
    (τ : ℝ → ℝ) {α β : ℝ} (hτ : MapsTo τ (Icc α β) (Icc a b))
    {K : Set M} (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ s ∈ Icc α β,
      metricDerivNormSupOn K p
        (scaleMetric c hc (Diffeomorph.pullbackMetricCross (G j (τ s)) D))
        (scaleMetric c hc (Diffeomorph.pullbackMetricCross (Gmin (τ s)) D))
        (scaleMetric c hc (Diffeomorph.pullbackMetricCross R D)) < ε := by
  have hloss := metricJetScaleLoss_pos c p
  obtain ⟨j₀, hj₀⟩ := hconv (D '' K) (hK.image D.continuous) p
    (ε / metricJetScaleLoss c p) (div_pos hε hloss)
  refine ⟨j₀, fun j hj s hs => ?_⟩
  have hbound := metricDerivNormSupOn_scale_all_le c hc hK p
    (Diffeomorph.pullbackMetricCross (G j (τ s)) D)
    (Diffeomorph.pullbackMetricCross (Gmin (τ s)) D)
    (Diffeomorph.pullbackMetricCross R D)
  rw [metricDerivNormSupOn_pullbackCross_image] at hbound
  have hsmall := mul_lt_mul_of_pos_left (hj₀ j hj (τ s) (hτ hs)) hloss
  rw [mul_div_cancel₀ _ hloss.ne'] at hsmall
  exact hbound.trans_lt hsmall

end RicciFlow.VolumeDichotomy
