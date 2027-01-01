/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciGeometricEnergyExcess
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScaledLocalRicciCutoff
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! Actual metric scaling localizes geometric energy excess to a unit ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
  Analysis Analysis.Parabolic.Moser
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At the center of a unit Ricci ball, actual squared excess normalized by
its quarter-ball volume controls every smooth nonnegative small-potential
subsolution. Scaling is performed on the metric, connection, and measure. -/
theorem energy_excess_at_center_of_unit_ricci_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {κ A δ : ℝ}
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : κ ≤ A * δ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 1)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {e : M → ℝ} (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (riemannianBallOf g o 1))
    (he0 : ∀ x ∈ riemannianBallOf g o 1, 0 ≤ e x)
    (hΔ : ∀ x ∈ riemannianBallOf g o 1, -κ * e x ≤ laplacian (LeviCivita g) g e x)
    (herr : (∫ y in riemannianClosedBallOf g o (1 / 4), (e y - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 *
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 4))) :
    e o ≤ 1 + 2 * ricciMoserMeanValueBound (Module.finrank ℝ E) (1 / 4) (1 / 2)
      (A / 2) (2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2) * δ := by
  let g' := scaleMetric 4 (by norm_num) g
  have hsqrt : Real.sqrt 4 = 2 := by norm_num
  have hball (r : ℝ) : riemannianBallOf g' o r = riemannianBallOf g o (r / 2) := by
    have hh := riemannianBallOf_scaleMetric 4 (by norm_num) g o (r / 2)
    rw [hsqrt, show 2 * (r / 2) = r by ring] at hh
    exact hh
  have hclosed (r : ℝ) :
      riemannianClosedBallOf g' o r = riemannianClosedBallOf g o (r / 2) := by
    have hh := riemannianClosedBallOf_scaleMetric 4 (by norm_num) g o (r / 2)
    rw [hsqrt, show 2 * (r / 2) = r by ring] at hh
    exact hh
  have hball2 : riemannianBallOf g' o 2 = riemannianBallOf g o 1 := by
    rw [hball]; norm_num
  have hhalf : riemannianBallOf g' o (1 / 2) = riemannianBallOf g o (1 / 4) := by
    rw [hball]; norm_num
  have hchalf : riemannianClosedBallOf g' o (1 / 2) =
      riemannianClosedBallOf g o (1 / 4) := by rw [hclosed]; norm_num
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    have hx' : x ∈ riemannianBallOf g o 1 := by rwa [hball2] at hx
    have hh := hRic x hx' v
    change -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (scaleMetric 4 (by norm_num) g).inner x v v ≤
      ricciTensor (scaleMetric 4 (by norm_num) g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hm : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hv := metric_inner_self_nonneg g x v
    nlinarith
  have he' : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (riemannianBallOf g' o 2) := hball2 ▸ he
  have he0' : ∀ x ∈ riemannianBallOf g' o 2, 0 ≤ e x := by rwa [hball2]
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 1))
  have hΔ' : ∀ x ∈ riemannianBallOf g' o 2,
      -(κ / 4) * e x ≤ laplacian (LeviCivita g') g' e x := by
    intro x hx
    have hx' : x ∈ riemannianBallOf g o 1 := by rwa [hball2] at hx
    have hh := hΔ x hx'
    change _ ≤ laplacian (LeviCivita (scaleMetric 4 (by norm_num) g))
      (scaleMetric 4 (by norm_num) g) e x
    have hconn : LeviCivita (scaleMetric 4 (by norm_num) g) = LeviCivita g :=
      lcConn_scaleMetric 4 (by norm_num) g
    rw [hconn, laplacian_scaleMetric 4 (by norm_num) (LeviCivita g) g
      ((gradientFun_contMDiffAt g (he.contMDiffAt (hU.mem_nhds hx'))).mdifferentiableAt (by simp))]
    calc
      -(κ / 4) * e x = (4 : ℝ)⁻¹ * (-κ * e x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hvol : riemannianVolumeMeasure I M g' =
      ENNReal.ofReal (2 : ℝ) ^ Module.finrank ℝ E • riemannianVolumeMeasure I M g := by
    simpa only [hsqrt] using volume_scaleMetric 4 (by norm_num) g
  have herr' : (∫ y in riemannianClosedBallOf g' o (1 / 2), (e y - 1) ^ 2
      ∂riemannianVolumeMeasure I M g') ≤ δ ^ 2 *
      (riemannianVolumeMeasure I M g').real (riemannianBallOf g' o (1 / 2)) := by
    rw [hvol, hchalf, hhalf, Measure.restrict_smul, integral_smul_measure,
      measureReal_ennreal_smul_apply, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left herr
      (ENNReal.toReal_nonneg : 0 ≤ (ENNReal.ofReal (2 : ℝ) ^ Module.finrank ℝ E).toReal)]
  have hh := energy_excess_le_of_local_ricci g' (hg.scaleMetric 4 (by norm_num)) hn o
    (a := 1 / 4) (b := 1 / 2) (κ := κ / 4) (A := A / 4)
    (by norm_num) (by norm_num) le_rfl (by positivity) (by positivity) hδ hδ1
    (by nlinarith) hRic' he' he0' hΔ' herr'
  have ho : o ∈ riemannianBallOf g' o (1 / 4) := by
    change riemannianEDistOf g' o o < ENNReal.ofReal (1 / 4 : ℝ)
    rw [riemannianEDistOf_self]
    norm_num
  simpa only [show 2 * (A / 4) = A / 2 by ring] using! hh o ho
end DifferentialGeometry
