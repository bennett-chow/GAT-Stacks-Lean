/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.FirstMoment

/-! A uniform absolute first curvature moment on the original two-ball at small Ricci norm. -/
noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Integral.Measure Tensor0SBundle DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- A dilation by two converts the subcritical unit-ball estimate to the original two-ball
while preserving explicit lower volume and Ricci bounds. -/
theorem exists_two_ball_curvature_moment {v : ℝ} (hv : 0 < v) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 / 4) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      (∫⁻ y in riemannianBallOf g p 2, ENNReal.ofReal (riemannCurvatureNorm g y)
        ∂riemannianVolumeMeasure (𝓡 4) M g) ≤ K := by
  obtain ⟨K,hK,H⟩ := exists_unit_lintegral_curvature_bound (v := v/16) (by positivity)
  refine ⟨4*K,ENNReal.mul_ne_top (by norm_num) hK,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  let G := scaleMetric ((2:ℝ)⁻¹^2) (sq_pos_of_pos (by norm_num)) g
  have hB : riemannianBallOf G p 1 = riemannianBallOf g p 2 := by
    have hh := riemannianBallOf_scaleMetric ((2:ℝ)⁻¹^2) (by positivity) g p 2
    rw [show Real.sqrt ((2:ℝ)⁻¹^2) * 2 = 1 by
      rw [Real.sqrt_sq (inv_nonneg.mpr (by norm_num : (0:ℝ) ≤ 2))]; norm_num] at hh
    exact hh
  have hR (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3 := by
    dsimp only [G]; rw [metricRicci_norm_scale,inv_pow,inv_inv]
    linarith [hRic z]
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfin : μ (riemannianBallOf g p 2) ≠ ⊤ := ((measure_mono
    (show riemannianBallOf g p 2 ⊆ riemannianClosedBallOf g p 2 from
      fun _ hy => (show _ < ENNReal.ofReal _ from hy).le)).trans_lt
      (hg.closedEBall_isCompact p 2).measure_lt_top).ne
  have hV₂ : v ≤ μ.real (riemannianBallOf g p 2) := hvol.trans
    (measureReal_mono (riemannianBallOf_mono g p (by norm_num))
      hfin)
  have hVG : v/16 ≤ (riemannianVolumeMeasure (𝓡 4) M G).real (riemannianBallOf G p 1) := by
    rw [show (riemannianVolumeMeasure (𝓡 4) M G).real (riemannianBallOf G p 1) = _
      from volume_real_blowup_ball g p (by norm_num : (0:ℝ) < 2) 1,mul_one,
      finrank_euclideanSpace_fin]
    dsimp only [μ] at hV₂
    linarith
  have hm := H M G (hg.scaleMetric _ _) p hR hVG
  rw [hB,lintegral_curvature_scale_four g (2:ℝ)⁻¹ (by norm_num)] at hm
  have h := mul_le_mul' (le_refl (4:ℝ≥0∞)) hm
  have hf : (4:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)⁻¹^2) = 1 := by
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rwa [← mul_assoc,hf,one_mul] at h

end DifferentialGeometry.FourManifold
