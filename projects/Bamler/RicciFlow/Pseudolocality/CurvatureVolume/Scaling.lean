/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Statements
import RicciFlow.Geometry.Curvature.Metric.NormScaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-!
# Exact curvature-volume transport under parabolic scaling

The available duration, the original radius, both included time faces, and
actual extended volume are transported together. These are equivalences of
the geometric inputs and estimates, not proofs of pseudolocality.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Initial full-curvature and volume hypotheses scale on the same actual ball. -/
theorem InitialCurvatureVolume.scaleMetric
    {g : SmoothRiemannianMetric I M} {p : M} {r δ : ℝ}
    (h : InitialCurvatureVolume g p r δ) (c : ℝ) (hc : 0 < c) :
    InitialCurvatureVolume (scaleMetric c hc g) p (Real.sqrt c * r) δ := by
  have hball := riemannianBallOf_scaleMetric c hc g p r
  constructor
  · intro x hx
    rw [hball] at hx
    change Real.sqrt _ ≤ _
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    have hh := mul_le_mul_of_nonneg_left (h.1 x hx) (inv_nonneg.mpr hc.le)
    have heq : c⁻¹ * (1 / r ^ 2) = 1 / (Real.sqrt c * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      field_simp
    exact hh.trans_eq heq
  · rw [hball, volume_scale_apply, ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow]
    calc
      _ = ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E *
          (ENNReal.ofReal (1 - δ) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) *
            ENNReal.ofReal r ^ Module.finrank ℝ E) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl h.2

omit [SigmaCompactSpace M] in
/-- Exact available-duration and moving-ball transport, with both time faces. -/
theorem CurvatureVolumeEstimate.parabolic
    {g : ℝ → SmoothRiemannianMetric I M} {p : M} {a T r ε : ℝ}
    (h : CurvatureVolumeEstimate g p a T r ε) (c : ℝ) (hc : 0 < c) :
    CurvatureVolumeEstimate (fun s => scaleMetric c hc (g (a + s / c)))
      p 0 (c * T) (Real.sqrt c * r) ε := by
  have hrad : ε * (Real.sqrt c * r) = Real.sqrt c * (ε * r) := by ring
  have hsq : (ε * (Real.sqrt c * r)) ^ 2 = c * (ε * r) ^ 2 := by
    rw [hrad, mul_pow, Real.sq_sqrt hc.le]
  intro s hs x hx
  have hs' : 0 ≤ s ∧ s ≤ min (c * T) (c * (ε * r) ^ 2) := by
    simpa only [zero_add, hsq, mem_Icc] using hs
  have ht : a + s / c ∈ Icc a (a + min T ((ε * r) ^ 2)) := by
    refine ⟨by linarith [div_nonneg hs'.1 hc.le], ?_⟩
    have h1 : s ≤ c * T := hs'.2.trans (min_le_left _ _)
    have h2 : s ≤ c * (ε * r) ^ 2 := hs'.2.trans (min_le_right _ _)
    have hb : s / c ≤ min T ((ε * r) ^ 2) := le_min
      ((div_le_iff₀ hc).mpr (by nlinarith only [h1]))
      ((div_le_iff₀ hc).mpr (by nlinarith only [h2]))
    linarith
  rw [hrad, riemannianBallOf_scaleMetric] at hx
  have hb := mul_le_mul_of_nonneg_left (h _ ht x hx) (inv_nonneg.mpr hc.le)
  change Real.sqrt _ ≤ _
  rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
  have heq : c⁻¹ * (1 / (ε * r) ^ 2) = 1 / (ε * (Real.sqrt c * r)) ^ 2 := by
    rw [hsq]
    field_simp
  exact hb.trans_eq heq

omit [SigmaCompactSpace M] in
/-- Recover the original bound from a scaled estimate without shortening its initial radius. -/
theorem curvatureVolumeEstimate_of_parabolic
    {g : ℝ → SmoothRiemannianMetric I M} {p : M} {a T r ε : ℝ}
    (c : ℝ) (hc : 0 < c)
    (h : CurvatureVolumeEstimate (fun s => scaleMetric c hc (g (a + s / c)))
      p 0 (c * T) (Real.sqrt c * r) ε) :
    CurvatureVolumeEstimate g p a T r ε := by
  have hrad : ε * (Real.sqrt c * r) = Real.sqrt c * (ε * r) := by ring
  have hsq : (ε * (Real.sqrt c * r)) ^ 2 = c * (ε * r) ^ 2 := by
    rw [hrad, mul_pow, Real.sq_sqrt hc.le]
  intro t ht x hx
  have htime : a + (c * (t - a)) / c = t := by field_simp; ring
  have hs : c * (t - a) ∈ Icc 0 (0 + min (c * T) ((ε * (Real.sqrt c * r)) ^ 2)) := by
    rw [zero_add, hsq]
    refine ⟨mul_nonneg hc.le (sub_nonneg.mpr ht.1), le_min ?_ ?_⟩
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.2, min_le_left T ((ε * r) ^ 2)]) hc.le
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.2, min_le_right T ((ε * r) ^ 2)]) hc.le
  have hx' : x ∈ riemannianBallOf
      (scaleMetric c hc (g (a + (c * (t - a)) / c))) p (ε * (Real.sqrt c * r)) := by
    rwa [htime, hrad, riemannianBallOf_scaleMetric]
  have hb := h _ hs x hx'
  change curvatureNorm (scaleMetric c hc (g (a + (c * (t - a)) / c))) x ≤ _ at hb
  rw [htime] at hb
  change Real.sqrt _ ≤ _ at hb
  rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric, hsq] at hb
  have hh := mul_le_mul_of_nonneg_left hb hc.le
  have hl : c * (c⁻¹ * curvatureNorm (g t) x) = curvatureNorm (g t) x := by
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hr : c * (1 / (c * (ε * r) ^ 2)) = 1 / (ε * r) ^ 2 := by field_simp
  change c * (c⁻¹ * curvatureNorm (g t) x) ≤ c * (1 / (c * (ε * r) ^ 2)) at hh
  rwa [hl, hr] at hh

end RicciFlow.Pseudolocality
