/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureEnergy.Measure
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling
import RicciFlow.CheegerNaber2015.EffectiveRegularity.CurvatureBounds

/-! Control of the first ambient curvature moment on normalized good-scale two-balls. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Curvature Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Integral.Measure Tensor0SBundle
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The unnormalized first curvature moment of any set scales by the square of length
in dimension four. The measure and the full curvature norm both use the scaled metric. -/
theorem lintegral_curvature_scale_four (g : SmoothRiemannianMetric (𝓡 4) M)
    (a : ℝ) (ha : 0 < a) (s : Set M) :
    let G := scaleMetric (a^2) (sq_pos_of_pos ha) g
    (∫⁻ x in s, ENNReal.ofReal (riemannCurvatureNorm G x) ∂riemannianVolumeMeasure (𝓡 4) M G) =
      ENNReal.ofReal (a^2) *
        ∫⁻ x in s, ENNReal.ofReal (riemannCurvatureNorm g x)
          ∂riemannianVolumeMeasure (𝓡 4) M g := by
  dsimp only
  have h(x : M) := riemannCurvatureNorm_scaleMetric g a ha x
  simp_rw [h,ENNReal.ofReal_mul (sq_nonneg a⁻¹)]
  have hv := volume_scaleMetric (a^2) (sq_pos_of_pos ha) g
  rw [Real.sqrt_sq ha.le,finrank_euclideanSpace_fin] at hv
  rw [hv,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_pow ha.le,
    ← ENNReal.ofReal_mul (pow_nonneg ha.le _)]
  congr 2
  field_simp

/-- The subcritical curvature theorem bounds the unnormalized first moment on the unit
ball using only the lower unit volume and a full Ricci norm bound. -/
theorem exists_unit_lintegral_curvature_bound {v : ℝ} (hv : 0 < v) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      (∫⁻ y in riemannianBallOf g p 1, ENNReal.ofReal (riemannCurvatureNorm g y)
        ∂riemannianVolumeMeasure (𝓡 4) M g) ≤ K := by
  obtain ⟨A,hA,HA⟩ := exists_curvature_moment_and_einstein_tube_bound
    (n := 4) (by norm_num) hv (q := 1) (by norm_num) (by norm_num)
  let V := modelVolume (-1) 4 1
  refine ⟨ENNReal.ofReal (A*V),ENNReal.ofReal_ne_top,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hR
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  let B := riemannianBallOf g p 1
  obtain ⟨hi,havg,_⟩ := HA M g hg p (by norm_num; exact hR) hvol
  simp only [Real.rpow_one] at hi havg
  have hlow := ricciBoundedBelow_of_metricRicci_norm_le g 3 hR
  have hm := (riemannianBallOf_volume_model_comparison g hg (-1) (by simpa using hlow)
    p zero_lt_one le_rfl (by norm_num)).2
  rw [finrank_euclideanSpace_fin] at hm
  have hV : 0 < V := modelVolume_pos (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩
  have hvB : μ.real B ≤ V := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
    (le_of_eq (ENNReal.toReal_ofReal hV.le))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (riemannCurvatureNorm_nonneg g))]
  exact ENNReal.ofReal_le_ofReal (((div_le_iff₀ (hv.trans_le hvol)).mp havg).trans
    (mul_le_mul_of_nonneg_left hvB hA.le))

end DifferentialGeometry.FourManifold
