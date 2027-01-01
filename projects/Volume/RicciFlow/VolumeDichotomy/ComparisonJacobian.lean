/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformJets

/-! # Actual four-dimensional volume Jacobian comparison

These are the Riemannian Jacobians of the comparison metrics. Their errors
are derived from metric inner-product comparison, rather than included in the
heat-kernel compactness assumption.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The true volume densities are close whenever both metric comparisons have
factor `1 + δ`. Dimension four gives an explicit polynomial modulus. -/
theorem volumeDensity_difference_le_of_inner_comparison
    (hdim : Module.finrank ℝ E = 4) (R g h : SmoothRiemannianMetric I M)
    (x : M) {δ A : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : riemannianVolumeDensity R g x ≤ A)
    (hgh : ∀ v : TangentSpace I x, h.inner x v v ≤ (1 + δ) * g.inner x v v)
    (hhg : ∀ v : TangentSpace I x, g.inner x v v ≤ (1 + δ) * h.inner x v v) :
    |riemannianVolumeDensity R h x - riemannianVolumeDensity R g x| ≤ 12 * δ * A := by
  have hscale : Real.sqrt ((1 + δ) ^ Module.finrank ℝ E) = (1 + δ) ^ 2 := by
    rw [hdim, show (1 + δ) ^ 4 = ((1 + δ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have huv := riemannianVolumeDensity_le_of_inner_le g h (by positivity : 0 < 1 + δ) x hgh
  have hvu := riemannianVolumeDensity_le_of_inner_le h g (by positivity : 0 < 1 + δ) x hhg
  rw [hscale] at huv hvu
  have hb := (riemannianVolumeDensity_pos R g x).le
  have hc := (riemannianVolumeDensity_pos R h x).le
  have hAb : 0 ≤ A := hb.trans hA
  have hcb : riemannianVolumeDensity R h x ≤
      riemannianVolumeDensity R g x * (1 + δ) ^ 2 := by
    rw [← riemannianVolumeDensity_mul R g h x]
    exact mul_le_mul_of_nonneg_left huv hb
  have hbc : riemannianVolumeDensity R g x ≤
      riemannianVolumeDensity R h x * (1 + δ) ^ 2 := by
    rw [← riemannianVolumeDensity_mul R h g x]
    exact mul_le_mul_of_nonneg_left hvu hc
  have hk : (1 + δ) ^ 2 ≤ 4 := by nlinarith
  have hcA : riemannianVolumeDensity R h x ≤ 4 * A :=
    hcb.trans ((mul_le_mul hA hk (sq_nonneg _) hAb).trans_eq (mul_comm A 4))
  have hkδ : (1 + δ) ^ 2 - 1 ≤ 3 * δ := by nlinarith
  apply abs_sub_le_iff.mpr
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hkδ hb
    have h2 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 3 * δ)
    nlinarith [mul_nonneg hδ hAb]
  · have h1 := mul_le_mul_of_nonneg_right hkδ hc
    have h2 := mul_le_mul_of_nonneg_left hcA (by positivity : 0 ≤ 3 * δ)
    nlinarith

/-- The metric comparison is derived directly from the actual covariant
zero-jet error in an arbitrary fixed reference metric. -/
theorem volumeDensity_difference_le_of_metric_zero_jet
    (hdim : Module.finrank ℝ E = 4) (R g h : SmoothRiemannianMetric I M)
    (x : M) {L η A : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hsmall : η * L ≤ 1 / 2)
    (hA : riemannianVolumeDensity R g x ≤ A)
    (hR : ∀ v : TangentSpace I x, R.inner x v v ≤ L * g.inner x v v)
    (hjet : metricDerivNorm 0 h g R x ≤ η) :
    |riemannianVolumeDensity R h x - riemannianVolumeDensity R g x| ≤
      24 * (η * L) * A := by
  have hu : 0 ≤ η * L := mul_nonneg hη hL
  have herr (v : TangentSpace I x) :
      |h.inner x v v - g.inner x v v| ≤ (η * L) * g.inner x v v := by
    have hR0 := metric_inner_self_nonneg R x v
    calc
      _ ≤ metricDerivNorm 0 h g R x * Real.sqrt (R.inner x v v) *
          Real.sqrt (R.inner x v v) := metricDifference_abs_le h g R x v v
      _ = metricDerivNorm 0 h g R x * R.inner x v v := by
        rw [mul_assoc, Real.mul_self_sqrt hR0]
      _ ≤ η * (L * g.inner x v v) := mul_le_mul hjet (hR v) hR0 hη
      _ = _ := by ring
  have hupper (v : TangentSpace I x) :
      h.inner x v v ≤ (1 + 2 * (η * L)) * g.inner x v v := by
    have he := (abs_le.mp (herr v)).2
    have hg0 := metric_inner_self_nonneg g x v
    nlinarith [mul_nonneg hu hg0]
  have hlower (v : TangentSpace I x) :
      g.inner x v v ≤ (1 + 2 * (η * L)) * h.inner x v v := by
    have he := (abs_le.mp (herr v)).1
    have hg0 := metric_inner_self_nonneg g x v
    have hh0 := metric_inner_self_nonneg h x v
    have hz : 0 ≤ (η * L) * (1 - 2 * (η * L)) := mul_nonneg hu (by linarith)
    have hm := mul_nonneg hz hg0
    have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + 2 * (η * L) by positivity)
    nlinarith
  have hb := volumeDensity_difference_le_of_inner_comparison hdim R g h x
    (show 0 ≤ 2 * (η * L) by positivity) (show 2 * (η * L) ≤ 1 by linarith)
    hA hupper hlower
  convert hb using 1; ring

/-- Compact uniform convergence of actual volume Jacobians, derived from
covariant metric convergence in the original fixed reference. The two model
bounds are finite compact-family bounds, not convergence assumptions. -/
theorem eventually_volumeDensity_difference_le
    (hdim : Module.finrank ℝ E = 4) (R : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    {C : Set M} (hC : IsCompact C) (S : Set ℝ)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ S,
      metricDerivNormSupOn C 0 (G j t) (g t) R < η)
    {L A : ℝ} (hL : 0 < L) (hA : 0 < A)
    (hvol : ∀ t ∈ S, ∀ x ∈ C, riemannianVolumeDensity R (g t) x ≤ A)
    (href : ∀ t ∈ S, ∀ x ∈ C, ∀ v : TangentSpace I x,
      R.inner x v v ≤ L * (g t).inner x v v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ S, ∀ x ∈ C,
      |riemannianVolumeDensity R (G j t) x - riemannianVolumeDensity R (g t) x| ≤ ε := by
  let η := min (1 / (2 * L)) (ε / (24 * L * A))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hsmall : η * L ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (min_le_left (1 / (2 * L)) (ε / (24 * L * A))) hL.le
    have he : 1 / (2 * L) * L = 1 / 2 := by field_simp
    exact hh.trans_eq he
  have herr : 24 * (η * L) * A ≤ ε := by
    have hh := mul_le_mul_of_nonneg_right
      (min_le_right (1 / (2 * L)) (ε / (24 * L * A))) (by positivity : 0 ≤ 24 * L * A)
    have he : ε / (24 * L * A) * (24 * L * A) = ε := div_mul_cancel₀ _ (by positivity)
    dsimp only [η] at *
    nlinarith
  filter_upwards [hconv η hη] with j hj
  intro t ht x hx
  have hp : metricDerivNorm 0 (G j t) (g t) R x ≤ η :=
    (derivNorm_le_sup hC (le_refl 0) (G j t) (g t) R hx).trans (hj t ht).le
  exact (volumeDensity_difference_le_of_metric_zero_jet hdim R (g t) (G j t) x
    hL.le hη.le hsmall (hvol t ht x hx) (href t ht x hx) hp).trans herr

end RicciFlow.VolumeDichotomy
