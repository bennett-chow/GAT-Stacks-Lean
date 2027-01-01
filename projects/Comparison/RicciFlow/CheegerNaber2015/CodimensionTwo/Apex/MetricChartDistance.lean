import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.NormalizedChart
import DifferentialGeometry.Geometry.Metric.ChartDistance.FirstExit
import DifferentialGeometry.Geometry.Metric.ChartDistance.InverseMetric
import DifferentialGeometry.Geometry.Metric.ConvexChartDistance

/-! Ambient distances and intrinsic balls in the normalized smooth coordinate chart. -/

noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} {r m L : ℝ}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem IsMetricBallChart.edist_map_le (h : IsMetricBallChart g x r m L φ)
    {z w : Coordinates n} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    riemannianEDistOf g (φ z) (φ w) ≤ ENNReal.ofReal L * edist z w := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let C : ℝ≥0 := ⟨L, h.ellipticity.upper_nonneg⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal L :=
    (ENNReal.ofReal_eq_coe_nnreal h.ellipticity.upper_nonneg).symm
  rw [← hC]
  apply riemannianEDist_le_mul_edist_of_convex φ.open_source (h.smooth.of_le (by simp))
    h.source_eq.ge (convex_ball _ _) _ hz hw
  intro z hz v
  have hh := Real.sqrt_le_sqrt (h.ellipticity.upper z (h.source_eq ▸ hz) v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.ellipticity.upper_nonneg,
    Real.sqrt_sq (norm_nonneg _)] at hh
  have hn : ‖mfderiv (𝓡 n) (𝓡 n) φ z v‖ ≤ L * ‖v‖ := by
    rw [norm_eq_sqrt_real_inner]
    exact hh
  simpa only [ENNReal.ofReal_mul h.ellipticity.upper_nonneg, hC, ofReal_norm] using
    ENNReal.ofReal_le_ofReal hn

/-- Centered at any interior coordinate b, a short ambient path stays in the chart.
Consequently the inverse coordinate displacements satisfy the reciprocal length bound. -/
theorem IsMetricBallChart.capture [T2Space M] (h : IsMetricBallChart g x r m L φ)
    (b : Coordinates n) {R : ℝ} (hR : 0 < R) (hroom : ‖b‖ + R < r) {y : M}
    (hy : riemannianEDistOf g (φ b) y < ENNReal.ofReal (R * m)) :
    y ∈ φ '' ball b R ∧ edist (φ.symm y) b ≤ ENNReal.ofReal m⁻¹ * riemannianEDistOf g (φ b) y := by
  let A := (Homeomorph.subRight b).symm
  let ψ := A.transOpenPartialHomeomorph φ
  have hs (z : Coordinates n) : z ∈ ψ.source ↔ z + b ∈ φ.source := Iff.rfl
  have hf : ContMDiffOn (𝓡 n) (𝓡 n) 1 ψ ψ.source :=
    (h.smooth.of_le (by simp)).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun z => (hs z).mp)
  have hi : ContMDiffOn (𝓡 n) (𝓡 n) 1 ψ.symm ψ.target :=
    (h.smooth_inverse.of_le (by simp)).sub contMDiffOn_const
  have hsrc : closedBall 0 R ⊆ ψ.source := by
    intro z hz
    rw [hs, h.source_eq, mem_ball_zero_iff]
    exact (norm_add_le z b).trans_lt (by linarith only [mem_closedBall_zero_iff.mp hz, hroom])
  let C : ℝ≥0 := ⟨m⁻¹, (inv_pos.mpr h.ellipticity.lower_pos).le⟩
  have hC : 0 < C := inv_pos.mpr h.ellipticity.lower_pos
  have hCe : (C : ℝ≥0∞) = ENNReal.ofReal m⁻¹ := (ENNReal.ofReal_eq_coe_nnreal C.2).symm
  have hbound (y : M) (hy : y ∈ ψ '' ball 0 R) (v : TangentSpace (𝓡 n) y) :
      @norm (Coordinates n) _ (mfderiv (𝓡 n) (𝓡 n) ψ.symm y v) ≤
        (C : ℝ) * Real.sqrt (g.inner y v v) := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' := hsrc (ball_subset_closedBall hz)
    have hq (v : Coordinates n) : m ^ 2 * ‖v‖ ^ 2 ≤ pullbackLengthSq g ψ z v := by
      have hΓ := (h.smooth.contMDiffAt (φ.open_source.mem_nhds ((hs z).mp hz'))).mdifferentiableAt
        (by simp)
      have he : mfderiv (𝓡 n) (𝓡 n) ψ z v = mfderiv (𝓡 n) (𝓡 n) φ (z + b) v := by
        have hsA : ContMDiff (𝓡 n) (𝓡 n) ∞ A := (contDiff_id.add contDiff_const).contMDiff
        have hAz : mfderiv (𝓡 n) (𝓡 n) A z v = v := by
          have hD : fderiv ℝ A z = ContinuousLinearMap.id ℝ _ :=
            ((hasFDerivAt_id z).add_const b).fderiv
          rw [mfderiv_eq_fderiv, hD]
          rfl
        change mfderiv (𝓡 n) (𝓡 n) (φ ∘ A) z v = _
        rw [mfderiv_comp z hΓ (hsA.mdifferentiable (by simp) z)]
        exact congrArg (mfderiv (𝓡 n) (𝓡 n) φ (z + b)) hAz
      simp only [pullbackLengthSq, he]
      exact h.ellipticity.lower (z + b) ((hs z).mp hz') v
    have hn := norm_mfderiv_symm_le_inv_sqrt_mul (V := Coordinates n) g ψ hf hi hz'
      (sq_pos_of_pos h.ellipticity.lower_pos) hq v
    rwa [Real.sqrt_sq h.ellipticity.lower_pos.le] at hn
  have hψ0 : ψ 0 = φ b := by change φ (0 + b) = φ b; rw [zero_add]
  have hshort : riemannianEDistOf g (ψ 0) y < ENNReal.ofReal R / C := by
    rwa [hψ0, hCe, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr h.ellipticity.lower_pos),
      div_inv_eq_mul]
  obtain ⟨z, hz, rfl⟩ := mem_chart_ball_of_riemannianEDistOf_lt g ψ hR hsrc hi hC hbound hshort
  have hdisp := edist_chart_symm_center_le_riemannianEDistOf g ψ hR hsrc hi hC hbound hshort
  have hzs := hsrc (ball_subset_closedBall hz)
  refine ⟨⟨z + b, by simpa [mem_ball, dist_eq_norm] using hz, rfl⟩, ?_⟩
  rw [ψ.left_inv hzs, hψ0, hCe] at hdisp
  change edist (φ.symm (φ (z + b))) b ≤ _
  simpa only [φ.left_inv ((hs z).mp hzs), edist_dist, dist_eq_norm, add_sub_cancel_right,
    sub_zero] using hdisp

end DifferentialGeometry.HarmonicRadius
