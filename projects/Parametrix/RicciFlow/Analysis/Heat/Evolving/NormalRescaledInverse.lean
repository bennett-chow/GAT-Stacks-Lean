/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas

/-! # Actual rescaled normal vectors for near-diagonal geometric points -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Each point at actual metric distance at most sqrt(h), for a uniformly
small positive h, is the actual exponential of sqrt(h) times a vector in the
unit metric tangent ball. The retained normal radius is independent of the pole. -/
theorem NormalParametrixAtlas.exists_rescaled_normal_vector
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {t h : ℝ}
    (ht : t ∈ J) (hh : 0 < h) (hr : Real.sqrt h < d.radius) (x y : M)
    (hd : riemannianEDistOf (g t) x y ≤ ENNReal.ofReal (Real.sqrt h)) :
    ∃ v : TangentSpace I x, (g t).inner x v v ≤ 1 ∧
      expMap (g t) x (Real.sqrt h • v) = y := by
  obtain ⟨i, u, hu, heu⟩ := d.cover x
  have hbase : (t, x) ∈ (d.tubes i).base := by
    rw [← heu]
    exact d.tube_base i t ht u (d.core_subset i hu)
  obtain ⟨Ψ, hsrc, htgt, hY⟩ := (d.tubes i).slice (t, x) hbase
  have hrad : Real.sqrt h < (d.tubes i).radius :=
    hr.trans (by linarith [d.tube_radius i, d.radius_pos])
  have hy : y ∈ (fun w => expMap (g t) x
      (orthonormalFrameVector b (coordinateMetricFrame g (d.cores i).center) (t, x) w)) ''
      Metric.closedBall (0 : E) (Real.sqrt h) := by
    rw [normalCoordinate_image_closedBall b (coordinateMetricFrame g (d.cores i).center)
      g (t, x) (Real.sqrt_nonneg _) hrad Ψ hsrc htgt hY
      (fun w hw => (d.tubes i).radial_distance (t, x) hbase w hw)]
    exact hd
  obtain ⟨w, hw, hew⟩ := hy
  have hnw : ‖w‖ ≤ Real.sqrt h := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hroot : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsource : x ∈ (chartAt H (d.cores i).center).source := by
    rw [← extChartAt_source (I := I), ← heu]
    exact (extChartAt I (d.cores i).center).map_target ((d.cores i).subset_target hu)
  have horth := (contMDiffOn_coordinateMetricFrame g (d.cores i).center hJ₀ hg).2
    (t, x) ⟨d.domain_time (t, x, x) (d.diagonal t ht x).1, hsource⟩
  let v₀ := orthonormalFrameVector b (coordinateMetricFrame g (d.cores i).center) (t, x) w
  have hi : (g t).inner x v₀ v₀ = ‖w‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using orthonormalFrameVector_inner b
      (coordinateMetricFrame g (d.cores i).center) g (t, x) horth w w
  refine ⟨(Real.sqrt h)⁻¹ • v₀, ?_, ?_⟩
  · have hratio : (Real.sqrt h)⁻¹ * ‖w‖ ≤ 1 := by
      calc
        _ ≤ (Real.sqrt h)⁻¹ * Real.sqrt h :=
          mul_le_mul_of_nonneg_left hnw (inv_nonneg.mpr hroot.le)
        _ = 1 := inv_mul_cancel₀ hroot.ne'
    have hratio0 : 0 ≤ (Real.sqrt h)⁻¹ * ‖w‖ := by positivity
    calc
      _ = ((Real.sqrt h)⁻¹ * ‖w‖) ^ 2 := by
        simp only [map_smul, smul_apply, smul_eq_mul, hi]
        ring
      _ ≤ 1 := by nlinarith
  · simpa only [smul_smul, mul_inv_cancel₀ hroot.ne', one_smul] using hew

end HeatParametrix
