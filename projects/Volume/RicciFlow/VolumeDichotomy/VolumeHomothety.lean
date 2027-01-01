/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AVR
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # The all-centers volume dichotomy is invariant under metric homothety

Source: `VolumeDichotomy02.tex`, normalization paragraph preceding the weighted
proof. These statements use actual open metric balls and their Riemannian
volumes. In dimension four the same finite asymptotic coefficient is preserved.
The quadratic estimate also covers the radii which rescale below one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- Exact scaling of every open ball volume in dimension four, including
nonpositive radii. The equality takes place in ENNReal before conversion to ℝ. -/
theorem fourDimensional_ball_volume_scale (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) (r : ℝ) :
    riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) o r) =
      ENNReal.ofReal (c ^ 2) *
        riemannianVolumeMeasure I M g (riemannianBallOf g o (r / Real.sqrt c)) := by
  have hs := Real.sqrt_pos.mpr hc
  have hr : Real.sqrt c * (r / Real.sqrt c) = r := by field_simp
  have hb := riemannianBallOf_scaleMetric c hc g o (r / Real.sqrt c)
  rw [hr] at hb
  rw [hb, volume_scale_apply, hdim]
  congr 1
  rw [← ENNReal.ofReal_pow hs.le]
  congr 1
  calc
    Real.sqrt c ^ 4 = (Real.sqrt c ^ 2) ^ 2 := by ring
    _ = c ^ 2 := by rw [Real.sq_sqrt hc.le]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem scaleMetric_back (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) :
    scaleMetric c⁻¹ (inv_pos.mpr hc) (scaleMetric c hc g) = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]

/-- The fourth-power ball-volume ratio is the original ratio at the rescaled
radius. Thus the asymptotic coefficient itself, not only its sign, is unchanged. -/
theorem fourDimensional_ball_volume_ratio_scale (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) (r : ℝ) :
    (riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) o r)).toReal / r ^ 4 =
      (riemannianVolumeMeasure I M g
        (riemannianBallOf g o (r / Real.sqrt c))).toReal / (r / Real.sqrt c) ^ 4 := by
  rw [fourDimensional_ball_volume_scale hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg c)]
  have hsq : Real.sqrt c ^ 4 = c ^ 2 := by
    calc
      Real.sqrt c ^ 4 = (Real.sqrt c ^ 2) ^ 2 := by ring
      _ = c ^ 2 := by rw [Real.sq_sqrt hc.le]
  rw [div_pow, hsq]
  by_cases hr : r = 0
  · simp [hr]
  field_simp [hr, ne_of_gt hc]

/-- Positive constant metric rescaling preserves any specified finite
four-dimensional asymptotic ball-volume coefficient at the same center. -/
theorem BallVolumeRatioLimit.scaleMetric (hdim : Module.finrank ℝ E = 4)
    {g : SmoothRiemannianMetric I M} {o : M} {L : ℝ}
    (h : BallVolumeRatioLimit g o L) (c : ℝ) (hc : 0 < c) :
    BallVolumeRatioLimit (scaleMetric c hc g) o L := by
  have hrad : Tendsto (fun r : ℝ => r / Real.sqrt c) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr hc)
  exact (h.comp hrad).congr (fun r =>
    (fourDimensional_ball_volume_ratio_scale hdim g c hc o r).symm)

/-- Rescaling preserves the same coefficient in both directions. -/
theorem ballVolumeRatioLimit_scaleMetric_iff (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) (L : ℝ) :
    BallVolumeRatioLimit (scaleMetric c hc g) o L ↔ BallVolumeRatioLimit g o L := by
  constructor
  · intro h
    simpa only [scaleMetric_back] using h.scaleMetric hdim c⁻¹ (inv_pos.mpr hc)
  · intro h
    exact h.scaleMetric hdim c hc

/-- Finiteness of every actual open-ball volume survives positive homothety. -/
theorem finite_ball_volumes_scaleMetric_iff (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) :
    (∀ r : ℝ, riemannianVolumeMeasure I M (scaleMetric c hc g)
      (riemannianBallOf (scaleMetric c hc g) o r) ≠ ⊤) ↔
    (∀ r : ℝ, riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ ⊤) := by
  have forward (g' : SmoothRiemannianMetric I M) (d : ℝ) (hd : 0 < d)
      (h : ∀ r : ℝ, riemannianVolumeMeasure I M g' (riemannianBallOf g' o r) ≠ ⊤) :
      ∀ r : ℝ, riemannianVolumeMeasure I M (scaleMetric d hd g')
        (riemannianBallOf (scaleMetric d hd g') o r) ≠ ⊤ := by
    intro r
    rw [fourDimensional_ball_volume_scale hdim]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h _)
  constructor
  · intro h
    simpa only [scaleMetric_back] using forward _ c⁻¹ (inv_pos.mpr hc) h
  · exact forward g c hc

/-- Positivity of the finite asymptotic coefficient and finiteness of all
open-ball volumes are simultaneously invariant at each center. -/
theorem positiveVolumeRatio_scaleMetric_iff (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) :
    PositiveVolumeRatio (scaleMetric c hc g) o ↔ PositiveVolumeRatio g o := by
  constructor
  · rintro ⟨finite, a, ha, limit⟩
    exact ⟨(finite_ball_volumes_scaleMetric_iff hdim g c hc o).mp finite, a, ha,
      (ballVolumeRatioLimit_scaleMetric_iff hdim g c hc o a).mp limit⟩
  · rintro ⟨finite, a, ha, limit⟩
    exact ⟨(finite_ball_volumes_scaleMetric_iff hdim g c hc o).mpr finite, a, ha,
      (ballVolumeRatioLimit_scaleMetric_iff hdim g c hc o a).mpr limit⟩

/-- A concrete quadratic constant valid for every radius at least one.
When the old radius is below one, monotonicity bounds its volume by V(1). -/
theorem AtMostQuadraticVolume.scaleMetric
    {g : SmoothRiemannianMetric I M} {o : M} (h : AtMostQuadraticVolume g o)
    (hdim : Module.finrank ℝ E = 4) (c : ℝ) (hc : 0 < c) :
    AtMostQuadraticVolume (scaleMetric c hc g) o := by
  obtain ⟨C, hC, bound⟩ := h
  refine ⟨C * (c + c ^ 2), mul_pos hC (by positivity), ?_⟩
  intro r hr
  rw [fourDimensional_ball_volume_scale hdim]
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hs := Real.sqrt_pos.mpr hc
  have hsq := Real.sq_sqrt hc.le
  by_cases ha : 1 ≤ r / Real.sqrt c
  · calc
      _ ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (C * (r / Real.sqrt c) ^ 2) :=
        mul_le_mul_right (bound _ ha) _
      _ = ENNReal.ofReal (c ^ 2 * (C * (r / Real.sqrt c) ^ 2)) :=
        (ENNReal.ofReal_mul (sq_nonneg c)).symm
      _ ≤ ENNReal.ofReal (C * (c + c ^ 2) * r ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have heq : c ^ 2 * (C * (r / Real.sqrt c) ^ 2) = C * c * r ^ 2 := by
          rw [div_pow, hsq]
          field_simp
        rw [heq]
        nlinarith [sq_nonneg c, sq_nonneg r, mul_nonneg (mul_nonneg hC.le (sq_nonneg c))
          (sq_nonneg r)]
  · have hsub : riemannianBallOf g o (r / Real.sqrt c) ⊆ riemannianBallOf g o 1 := by
      intro x hx
      exact lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge ha)))
    have hb : riemannianVolumeMeasure I M g (riemannianBallOf g o (r / Real.sqrt c)) ≤
        ENNReal.ofReal C :=
      (measure_mono hsub).trans (by simpa using bound 1 le_rfl)
    calc
      _ ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal C := mul_le_mul_right hb _
      _ = ENNReal.ofReal (c ^ 2 * C) := (ENNReal.ofReal_mul (sq_nonneg c)).symm
      _ ≤ ENNReal.ofReal (C * (c + c ^ 2) * r ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hr2 : 1 ≤ r ^ 2 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg hC.le (sq_nonneg c)) (sub_nonneg.mpr hr2),
          mul_nonneg (mul_nonneg hC.le hc.le) (sq_nonneg r)]

/-- The quadratic alternative is invariant, with its full radius range r ≥ 1. -/
theorem atMostQuadraticVolume_scaleMetric_iff (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (o : M) :
    AtMostQuadraticVolume (scaleMetric c hc g) o ↔ AtMostQuadraticVolume g o := by
  constructor
  · intro h
    simpa only [scaleMetric_back] using h.scaleMetric hdim c⁻¹ (inv_pos.mpr hc)
  · intro h
    exact h.scaleMetric hdim c hc

/-- The actual all-centers volume conclusion is invariant under every positive
constant rescaling of a four-dimensional metric. No soliton equation is needed. -/
theorem volumeDichotomyConclusion_scaleMetric_iff (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) :
    VolumeDichotomyConclusion (scaleMetric c hc g) ↔ VolumeDichotomyConclusion g := by
  simp only [VolumeDichotomyConclusion, positiveVolumeRatio_scaleMetric_iff hdim,
    atMostQuadraticVolume_scaleMetric_iff hdim]

end RicciFlow.VolumeDichotomy
