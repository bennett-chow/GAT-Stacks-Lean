/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeInjectivity
import RicciFlow.Pseudolocality.CurvatureVolume.Scaling

/-!
# Uniform noncollapse at the selected nearby centers

Local Bishop--Gromov transfers the original unit-ball volume to its quarter
ball; the triangle inequality places that ball in every nearby half ball.
No global curvature or Ricci bound is assumed. This is the recentering step
in Lu 2010, Proposition 2.1, before applying the static normal-coordinate lemma.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Pseudolocality
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison

/-- A positive dimensional lower-volume fraction for every nearby half ball. -/
def curvatureVolumeRecenteringFactor (n : ℕ) : ℝ :=
  Real.exp (-((n - 1 : ℕ) : ℝ)) * (1 / 8 : ℝ) ^ n

theorem curvatureVolumeRecenteringFactor_pos (n : ℕ) :
    0 < curvatureVolumeRecenteringFactor n := by
  unfold curvatureVolumeRecenteringFactor
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A half ball centered within the original quarter ball remains uniformly
noncollapsed, using only curvature control on the original unit ball. -/
theorem volume_half_ball_ge_of_unit_curvature_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p q : M)
    {v : ℝ≥0∞}
    (hRm : ∀ x ∈ riemannianBallOf g p 1, curvatureNorm g x ≤ 1)
    (hvol : v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1))
    (hq : q ∈ riemannianBallOf g p (1 / 4)) :
    ENNReal.ofReal (curvatureVolumeRecenteringFactor (Module.finrank ℝ E)) * v ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g q (1 / 2)) := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hRic : ∀ y ∈ riemannianBallOf g p 1, ∀ w : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 : ℝ) ^ 2) * g.inner y w w ≤
        ricciTensor g y w w := by
    intro y hy w
    simpa only [Nat.cast_sub hn, Nat.cast_one, one_pow, mul_one] using
      RicciFlow.Geometry.Curvature.ricci_lower_of_rmNorm_le g y hn (hRm y hy) w
  have hsmall := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hc p
    (q := 1) zero_le_one (r := 1 / 4) (by norm_num) (by norm_num) hRic
  have hv : ENNReal.ofReal (curvatureVolumeRecenteringFactor (Module.finrank ℝ E)) * v ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p (1 / 4)) := by
    exact (mul_le_mul' le_rfl hvol).trans (by
      simpa only [curvatureVolumeRecenteringFactor, one_mul, mul_one,
        show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using hsmall)
  apply hv.trans (measure_mono ?_)
  intro x hx
  change riemannianEDistOf g q x < ENNReal.ofReal (1 / 2)
  have hqp : riemannianEDistOf g q p < ENNReal.ofReal (1 / 4) := by
    simpa only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_comm] using hq
  have hh := (riemannianEDistOf_triangle g q p x).trans_lt (ENNReal.add_lt_add hqp hx)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hh
  norm_num at hh
  exact hh

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The whole nearby half ball lies inside the original unit ball. -/
theorem nearby_half_ball_subset_unit_ball
    (g : SmoothRiemannianMetric I M) (p q : M)
    (hq : q ∈ riemannianBallOf g p (1 / 4)) :
    riemannianBallOf g q (1 / 2) ⊆ riemannianBallOf g p 1 := by
  intro x hx
  have hh := (riemannianEDistOf_triangle g p q x).trans_lt (ENNReal.add_lt_add hq hx)
  change riemannianEDistOf g p x < ENNReal.ofReal 1
  apply hh.trans_le
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Scaling the nearby half ball to radius one preserves a uniform positive
volume lower bound and gives full curvature at most one. -/
theorem recentered_scaled_unit_curvature_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p q : M)
    {v : ℝ≥0∞}
    (hRm : ∀ x ∈ riemannianBallOf g p 1, curvatureNorm g x ≤ 1)
    (hvol : v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1))
    (hq : q ∈ riemannianBallOf g p (1 / 4)) :
    let G := scaleMetric 4 (by norm_num) g
    (∀ x ∈ riemannianBallOf G q 1, curvatureNorm G x ≤ 1) ∧
      ENNReal.ofReal (curvatureVolumeRecenteringFactor (Module.finrank ℝ E)) * v ≤
        riemannianVolumeMeasure I M G (riemannianBallOf G q 1) := by
  let G := scaleMetric 4 (by norm_num) g
  have hball : riemannianBallOf G q 1 = riemannianBallOf g q (1 / 2) := by
    have hh := riemannianBallOf_scaleMetric 4 (by norm_num) g q (1 / 2)
    norm_num at hh
    exact hh
  change (∀ x ∈ riemannianBallOf G q 1, curvatureNorm G x ≤ 1) ∧ _
  constructor
  · intro x hx
    have hh := hRm x (nearby_half_ball_subset_unit_ball g p q hq (hball ▸ hx))
    change Real.sqrt _ ≤ _
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    norm_num
    change (1 / 4 : ℝ) * curvatureNorm g x ≤ 1
    nlinarith
  · have hv := volume_half_ball_ge_of_unit_curvature_volume g hc p q hRm hvol hq
    rw [hball]
    rw [volume_scale_apply]
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (4 : ℝ)) ^ Module.finrank ℝ E := by
      norm_num
      exact one_le_pow₀ (by norm_num)
    exact hv.trans (by simpa only [one_mul] using mul_le_mul' hone (le_refl
      (riemannianVolumeMeasure I M g (riemannianBallOf g q (1 / 2)))))

end RicciFlow.Geometry.Comparison
