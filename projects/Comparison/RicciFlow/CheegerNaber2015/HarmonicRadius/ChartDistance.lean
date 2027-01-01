/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Ellipticity
import DifferentialGeometry.Geometry.Metric.ChartDistance.FirstExit
import DifferentialGeometry.Geometry.Metric.ChartDistance.InverseMetric
import DifferentialGeometry.Geometry.Metric.ConvexChartDistance

/-!
# Metric comparison inside a uniformly elliptic harmonic chart

The lower metric estimate uses a first exit from the image and therefore
controls the ambient Riemannian distance, allowing paths which leave the chart.
-/

noncomputable section
open Set Manifold Bundle Metric
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} {r m L : ℝ}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem IsChart.edist_map_le (h : IsChart g x r φ)
    (hE : IsUniformlyEllipticOn g φ (ball 0 r) m L)
    {z w : Coordinates n} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    riemannianEDistOf g (φ z) (φ w) ≤ ENNReal.ofReal L * edist z w := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let C : ℝ≥0 := ⟨L, hE.upper_nonneg⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal L :=
    (ENNReal.ofReal_eq_coe_nnreal hE.upper_nonneg).symm
  rw [← hC]
  apply riemannianEDist_le_mul_edist_of_convex isOpen_ball (h.smooth.of_le (by simp))
    (Subset.rfl : ball (0 : Coordinates n) r ⊆ ball 0 r) (convex_ball _ _) _ hz hw
  intro p hp v
  have hb := Real.sqrt_le_sqrt (hE.upper p hp v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE.upper_nonneg,
    Real.sqrt_sq (norm_nonneg _)] at hb
  have hr : ‖mfderiv (𝓡 n) (𝓡 n) φ p v‖ ≤ L * ‖v‖ := by
    rw [norm_eq_sqrt_real_inner]
    exact hb
  simpa only [ENNReal.ofReal_mul hE.upper_nonneg, hC, ofReal_norm] using
    ENNReal.ofReal_le_ofReal hr

variable [T2Space M]

/-- For every coordinate ball with closure strictly inside the source,
the intrinsic metric ball of the corresponding lower radius lies in its
image, with an exact center-to-point estimate for the inverse. -/
theorem IsChart.mem_image_and_edist_symm_of_edist_lt (h : IsChart g x r φ)
    (hE : IsUniformlyEllipticOn g φ (ball 0 r) m L)
    (b : Coordinates n) {R : ℝ} (hR : 0 < R) (hmargin : ‖b‖ + R < r)
    {y : M} (hy : riemannianEDistOf g (φ b) y < ENNReal.ofReal (R * m)) :
    y ∈ φ '' ball b R ∧ edist (φ.symm y) b ≤
      ENNReal.ofReal m⁻¹ * riemannianEDistOf g (φ b) y := by
  let Φ := φ.restr (ball 0 r)
  have hΦ : Φ.source = ball 0 r :=
    (φ.restr_source' _ isOpen_ball).trans (inter_eq_right.mpr h.source_subset)
  let A := (Homeomorph.subRight b).symm
  let ψ := A.toOpenPartialHomeomorph.trans Φ
  have hsource (z : Coordinates n) : z ∈ ψ.source ↔ z + b ∈ ball 0 r := by
    change _ ∈ univ ∧ z + b ∈ Φ.source ↔ _
    simp [hΦ]
  have htgt : ψ.target ⊆ φ '' ball 0 r := by
    rw [← ψ.image_source_eq_target]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z + b, (hsource z).mp hz, rfl⟩
  have hψ : ContMDiffOn (𝓡 n) (𝓡 n) 1 ψ ψ.source :=
    h.smooth.of_le (by simp) |>.comp
      ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) (fun z => (hsource z).mp)
  have hi : ContMDiffOn (𝓡 n) (𝓡 n) 1 ψ.symm ψ.target :=
    (h.smooth_inverse.of_le (by simp) |>.mono htgt).sub contMDiffOn_const
  have hsrc : closedBall 0 R ⊆ ψ.source := by
    intro z hz
    apply (hsource z).mpr
    rw [mem_ball_zero_iff]
    exact (norm_add_le z b).trans_lt (by linarith [mem_closedBall_zero_iff.mp hz])
  have hder (z : Coordinates n) (hz : z ∈ ψ.source) (v : Coordinates n) :
      mfderiv (𝓡 n) (𝓡 n) ψ z v = mfderiv (𝓡 n) (𝓡 n) φ (z + b) v := by
    have hforward := (h.smooth.contMDiffAt
      (isOpen_ball.mem_nhds ((hsource z).mp hz))).mdifferentiableAt (by simp)
    have hA : ContMDiff (𝓡 n) (𝓡 n) ∞ A := (contDiff_id.add contDiff_const).contMDiff
    have hAz : mfderiv (𝓡 n) (𝓡 n) A z v = v := by
      have hD : fderiv ℝ A z = ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id z).add_const b).fderiv
      rw [mfderiv_eq_fderiv, hD]
      rfl
    change mfderiv (𝓡 n) (𝓡 n) (φ ∘ A) z v = _
    rw [mfderiv_comp z hforward (hA.mdifferentiable (by simp) z)]
    exact congrArg (mfderiv (𝓡 n) (𝓡 n) φ (z + b)) hAz
  let C : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hE.lower_pos.le⟩
  have hC : 0 < C := inv_pos.mpr hE.lower_pos
  have hCe : (C : ℝ≥0∞) = ENNReal.ofReal m⁻¹ :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hE.lower_pos.le)).symm
  have hbound : ∀ y ∈ ψ '' ball 0 R, ∀ v : TangentSpace (𝓡 n) y,
      @norm (Coordinates n) _ (mfderiv (𝓡 n) (𝓡 n) ψ.symm y v) ≤ C * Real.sqrt (g.inner y v v) := by
    rintro _ ⟨z, hz, rfl⟩ v
    have hz' := hsrc (ball_subset_closedBall hz)
    have hq (w : Coordinates n) : m ^ 2 * ‖w‖ ^ 2 ≤
        g.inner (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z w) (mfderiv (𝓡 n) (𝓡 n) ψ z w) := by
      rw [hder z hz' w]
      exact hE.lower (z + b) ((hsource z).mp hz') w
    have hnorm := norm_mfderiv_symm_le_inv_sqrt_mul (V := Coordinates n) g ψ
      hψ hi hz' (sq_pos_of_pos hE.lower_pos) hq v
    rw [Real.sqrt_sq hE.lower_pos.le] at hnorm
    exact hnorm
  have he : ENNReal.ofReal R / C = ENNReal.ofReal (R * m) := by
    rw [hCe, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hE.lower_pos), div_inv_eq_mul]
  have hψ0 : ψ 0 = φ b := by change φ (0 + b) = _; rw [zero_add]
  have hshort : riemannianEDistOf g (ψ 0) y < ENNReal.ofReal R / C := by rwa [he, hψ0]
  obtain ⟨z, hz, rfl⟩ := mem_chart_ball_of_riemannianEDistOf_lt g ψ hR hsrc hi hC hbound hshort
  have hdist := edist_chart_symm_center_le_riemannianEDistOf g ψ hR hsrc hi hC hbound hshort
  have hzφ : z + b ∈ φ.source := h.source_subset ((hsource z).mp (hsrc (ball_subset_closedBall hz)))
  have hval : ψ z = φ (z + b) := rfl
  refine ⟨⟨z + b, by simpa [mem_ball, dist_eq_norm] using hz, rfl⟩, ?_⟩
  rw [hval, φ.left_inv hzφ, ← hψ0, ← hval, ← hCe]
  simpa [ψ.left_inv (hsrc (ball_subset_closedBall hz)), edist_dist, dist_eq_norm] using hdist

end DifferentialGeometry.HarmonicRadius
