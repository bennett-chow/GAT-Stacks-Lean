/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGaussian
import RicciFlow.Geometry.Metric.Family.CompactDistanceComparison
import RicciFlow.Geometry.Metric.Family.GaussianMass

/-! # Actual seed and residual bounds in one fixed reference distance -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Metric.Family
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- One common reference-distance Gaussian controls the supplied actual seed
and actual residual, with the exact natural residual gap power and no new atlas. -/
theorem NormalParametrixAtlas.reference_gaussian_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a ≤ z) (hKJ : Icc a z ⊆ J)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a z)
    (q : SmoothRiemannianMetric I M) :
    ∃ B ≥ 1, ∃ c > 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        B * riemannianGaussian q c (t - s) y x ∧
      |coefficientHeatOperator g (fun _ _ => 0)
        (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        B * (t - s) ^ N * riemannianGaussian q c (t - s) y x := by
  obtain ⟨B, hB, hb⟩ := d.parametrix_residual_gaussian_bounds_of_locallySmooth
    b g N haz hKJ hg
  obtain ⟨C, hC, hdist⟩ := LocallySmoothOn.exists_reference_sq_distance_bound hg isCompact_Icc q
  refine ⟨B, hB, 8 * C, by positivity, fun s t has hst htz x y => ?_⟩
  have hh := sub_pos.mpr hst
  have he := exp_gaussian_le_of_sq_distance_bound hC (by norm_num : (0 : ℝ) < 8) hh
    (hdist t ⟨has.trans hst.le, htz⟩ y x)
  have hBp : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨hP, hR⟩ := hb s t has hst htz x y
  constructor
  · have h := hP.trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg hBp (Real.rpow_nonneg hh.le _)))
    simpa only [riemannianGaussian, mul_assoc] using h
  · have h := hR.trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg hBp (Real.rpow_nonneg hh.le _)))
    have hp : (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) =
        (t - s) ^ N * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hh]
      rfl
    simpa only [hp, riemannianGaussian, mul_assoc] using h

end HeatParametrix
