/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# Intrinsic variation of the harmonic radius

A chart with lower length factor m loses at most intrinsic distance divided
by m when recentered. The extended inequality covers the values zero and
infinity and gives topological continuity without assuming finiteness.
-/

noncomputable section
open Set Filter Metric Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {m L : ℝ}

private theorem IsEllipticChart.radius_le_add_edist {x : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} (h : IsEllipticChart g m L x r φ) (y : M) :
    ENNReal.ofReal r ≤ ellipticHarmonicRadius g m L y +
      ENNReal.ofReal m⁻¹ * riemannianEDistOf g x y := by
  let D := riemannianEDistOf g x y
  let C := ENNReal.ofReal m⁻¹
  have hm := h.ellipticity.lower_pos
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'
  have hCf : C ≠ ⊤ := ENNReal.ofReal_ne_top
  by_cases hsmall : C * D < ENNReal.ofReal r
  · obtain ⟨R, _, hRdist, hRr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hsmall
    have hR : 0 < R := ENNReal.ofReal_pos.mp (bot_le.trans_lt hRdist)
    have hR' : R < r := (ENNReal.ofReal_lt_ofReal_iff h.chart.radius_pos).mp hRr
    have hd : riemannianEDistOf g (φ 0) y < ENNReal.ofReal (R * m) := by
      rw [h.chart.center]
      have hmul : C * ENNReal.ofReal (R * m) = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hm).le, show m⁻¹ * (R * m) = R by field_simp]
      exact (ENNReal.mul_lt_mul_iff_right hC hCf).mp (by rwa [hmul])
    obtain ⟨⟨b, hb, rfl⟩, hdisp⟩ := h.chart.mem_image_and_edist_symm_of_edist_lt h.ellipticity
      0 hR (by simpa only [norm_zero, zero_add] using hR') hd
    have hbn : ‖b‖ < r := (mem_ball_zero_iff.mp hb).trans hR'
    have hbS := h.chart.source_subset (mem_ball_zero_iff.mpr hbn)
    rw [φ.left_inv hbS, edist_dist, dist_zero_right, h.chart.center] at hdisp
    have hnew := (h.hasChart_translate b (sub_pos.mpr hbn)
      (by linarith : r - ‖b‖ + ‖b‖ ≤ r)).le_radius
    calc
      _ = ENNReal.ofReal (r - ‖b‖) + ENNReal.ofReal ‖b‖ := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hbn.le) (norm_nonneg _), sub_add_cancel]
      _ ≤ _ := add_le_add hnew hdisp
  · exact (le_of_not_gt hsmall).trans (le_add_left le_rfl)

theorem ellipticHarmonicRadius_le_add_edist (g : SmoothRiemannianMetric (𝓡 n) M)
    (m L : ℝ) (x y : M) :
    ellipticHarmonicRadius g m L x ≤ ellipticHarmonicRadius g m L y +
      ENNReal.ofReal m⁻¹ * riemannianEDistOf g x y := by
  apply iSup_le
  intro s
  obtain ⟨φ, hφ⟩ := s.property
  exact hφ.radius_le_add_edist y

private theorem continuous_of_radius_le_add_edist (g : SmoothRiemannianMetric (𝓡 n) M)
    (F : M → ℝ≥0∞) (C : ℝ≥0∞) (hCf : C ≠ ⊤)
    (h : ∀ x y, F x ≤ F y + C * riemannianEDistOf g x y) : Continuous F := by
  have hev (x : M) {δ : ℝ≥0} (hδ : 0 < δ) : ∀ᶠ y in 𝓝 x, C * riemannianEDistOf g x y < δ := by
    have hc : Continuous (fun y => C * riemannianEDistOf g x y) :=
      (ENNReal.continuous_const_mul hCf).comp (Geometry.Riemannian.continuous_riemannianEDist g x)
    apply hc.continuousAt.eventually_lt_const
    simpa only [riemannianEDistOf_self, mul_zero, ENNReal.coe_pos] using hδ
  apply continuous_iff_lower_upperSemicontinuous.mpr
  constructor
  · intro x t ht
    obtain ⟨δ, hδ, hgap⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp ht
    filter_upwards [hev x hδ] with y hy
    by_contra! hn
    exact (not_lt_of_ge ((h x y).trans (add_le_add hn hy.le))) hgap
  · intro x t ht
    obtain ⟨δ, hδ, hgap⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp ht
    filter_upwards [hev x hδ] with y hy
    have hz := h y x
    rw [riemannianEDistOf_comm g y x] at hz
    exact hz.trans_lt ((add_le_add le_rfl hy.le).trans_lt hgap)

theorem continuous_ellipticHarmonicRadius (g : SmoothRiemannianMetric (𝓡 n) M) (m L : ℝ) :
    Continuous (ellipticHarmonicRadius g m L) :=
  continuous_of_radius_le_add_edist g _ _ ENNReal.ofReal_ne_top
    (ellipticHarmonicRadius_le_add_edist g m L)

/-- For n < 1000 the entrywise condition itself gives the intrinsic variation
bound with the exact lower factor coming from the n coordinate errors. -/
theorem harmonicRadius_le_add_edist_of_dim_lt (g : SmoothRiemannianMetric (𝓡 n) M)
    (hn : n < 1000) (x y : M) :
    harmonicRadius g x ≤ harmonicRadius g y +
      ENNReal.ofReal (Real.sqrt (1 - (n : ℝ) / 1000))⁻¹ * riemannianEDistOf g x y := by
  simpa only [ellipticHarmonicRadius_eq_of_dim_lt g hn] using
    ellipticHarmonicRadius_le_add_edist g (Real.sqrt (1 - (n : ℝ) / 1000))
      (Real.sqrt (1 + (n : ℝ) / 1000)) x y

theorem continuous_harmonicRadius_of_dim_lt (g : SmoothRiemannianMetric (𝓡 n) M)
    (hn : n < 1000) : Continuous (harmonicRadius g) :=
  continuous_of_radius_le_add_edist g _ _ ENNReal.ofReal_ne_top
    (harmonicRadius_le_add_edist_of_dim_lt g hn)

end DifferentialGeometry.HarmonicRadius
