/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.DensityNearSet
import CheegerColdingNaber.Topology.MetricSpace.DenseAnchorSlope

/-! Actual almost-everywhere coarse slopes from uniform pointwise anchor estimates. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Uniform small-scale pointwise slope bounds on a set yield, at almost every
point of that set, coarse pair bounds on all sufficiently small balls. The
pairs may lie outside the original set. This is the density step used in
Cheeger's Lemma 6.24, with an explicit independent slope tolerance. -/
theorem ae_eventually_coarse_slope_of_anchor_bounds
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A K ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    (G : Set X) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hanchor : ∀ w ∈ G, ∀ y, dist w y ≤ r₀ → |F w - F y| ≤ (K : ℝ) * dist w y) :
    ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
        |F x - F y| ≤ ((K : ℝ) + χ) * dist x y := by
  let δ : ℝ≥0 := χ * ξ / (A + K + 1)
  have hδ : 0 < δ := div_pos (mul_pos hχ hξ) (by positivity)
  have hδreal : (0 : ℝ) < δ := hδ
  have hξreal : (0 : ℝ) < ξ := hξ
  have hidentity : ((A : ℝ) + K + 1) * δ = (χ : ℝ) * ξ := by
    simp only [δ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
    field_simp
  have hδbound : ((A : ℝ) + K) * δ ≤ (χ : ℝ) * ξ := by
    nlinarith
  filter_upwards [ae_eventually_closedBall_near_set μ G hδreal] with z hz
  have hradius : 0 < r₀ / (2 + (δ : ℝ)) := div_pos hr₀ (by positivity)
  filter_upwards [hz, (gt_mem_nhds hradius).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with R hnear hR hR0
  have hRpos : 0 < R := hR0
  have hRcoe : ((R.toNNReal : ℝ≥0) : ℝ) = R := Real.coe_toNNReal _ hRpos.le
  let T := closedBall z R
  let D := G ∩ closedBall z ((1 + (δ : ℝ)) * R)
  have hcover : IsCover (δ * R.toNNReal) T D := by
    intro x hx
    obtain ⟨w, hw, hd⟩ := hnear x hx
    refine ⟨w, hw, ?_⟩
    change edist x w ≤ ((δ * R.toNNReal : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    simpa only [NNReal.coe_mul, hRcoe] using hd
  have ha : ∀ w ∈ D, ∀ y ∈ T, |F w - F y| ≤ (K : ℝ) * dist w y := by
    intro w hw y hy
    apply hanchor w hw.1 y
    have hwz : dist w z ≤ (1 + (δ : ℝ)) * R := hw.2
    have hyz : dist y z ≤ R := hy
    have ht := dist_triangle w z y
    rw [dist_comm z y] at ht
    have hh : R * (2 + (δ : ℝ)) < r₀ := (lt_div_iff₀ (by positivity)).mp hR
    nlinarith
  have hs : 0 < ξ * R.toNNReal := mul_pos hξ (Real.toNNReal_pos.mpr hRpos)
  intro x hx y hy hxy
  have hc := hF.coarse_slope_of_dense_anchors hs hcover ha x hx y hy
    (by simpa only [NNReal.coe_mul, hRcoe] using hxy)
  simp only [NNReal.coe_mul, hRcoe] at hc
  have hcoeff : ((A : ℝ) + K) * ((δ : ℝ) * R) / ((ξ : ℝ) * R) ≤ χ := by
    apply (div_le_iff₀ (mul_pos hξreal hRpos)).mpr
    nlinarith
  exact hc.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hcoeff) dist_nonneg)
end MeasureTheory
