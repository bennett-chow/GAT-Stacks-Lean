/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalLaplacianDefectGradientEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Normalized original local gradient energy with an explicit relative-volume factor. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Relative volume comparison normalizes the original Laplacian-defect estimate.
The comparison factor is fixed by the two radii when the Ricci scale is at most one;
no absolute lower bound for either ball volume is assumed. -/
theorem normalized_gradient_le_local_laplacian_defect_and_large_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {r R q : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hy : 8 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (36 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o (8 * R)))
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x ∈ riemannianBallOf g o (8 * R), |f x| ≤ A) :
    (∫ x in riemannianBallOf g o r, normGradSqFun g f x
      ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) ≤
      4 * A * (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (4 * R) /
        hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) r) *
          ((∫ x in riemannianBallOf g o (4 * R), |laplacian (LeviCivita g) g f x|
            ∂riemannianVolumeMeasure I M g) /
              (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (4 * R))) +
      8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let S := riemannianBallOf g o r
  let B := riemannianBallOf g o (4 * R)
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (4 * R) /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) r
  let L := ∫ x in B, |laplacian (LeviCivita g) g f x| ∂μ
  let D := 8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2
  have hR : 0 < R := hr.trans_le hrR
  have hs := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hb := riemannianBall_volume_ne_zero_ne_top g hg o (show 0 < 4 * R by positivity)
  have hsp : 0 < μ.real S := ENNReal.toReal_pos hs.1 hs.2
  have hbp : 0 < μ.real B := ENNReal.toReal_pos hb.1 hb.2
  have hV : 0 ≤ V := (div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (show 0 < 4 * R by positivity))
    (hyperbolicRadialVolume_pos (by norm_num) hr)).le
  have hRic1 : ricciBoundedBelowOn g B
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx v
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    have hcoef : (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) ≤
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g x v)).trans
      (hRic x (riemannianBallOf_mono g o (by linarith : 4 * R ≤ 36 * R) hx) v)
  have hmass : μ B ≤ ENNReal.ofReal V * μ S :=
    riemannianBallOf_volume_le_hyperbolic_ratio g hg o (by norm_num) hr
      (by linarith : r ≤ 4 * R) hRic1
  have hratio : μ.real B / μ.real S ≤ V := by
    apply (div_le_iff₀ hsp).mpr
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.2) hmass
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] using hh
  have he := integral_gradient_le_local_laplacian_defect_and_large_radius
    g hg hn o y hr hrR hq hy hRic hf hA hbound
  change (∫ x in S, normGradSqFun g f x ∂μ) / μ.real S ≤ 4 * A * V * (L / μ.real B) + D
  change (∫ x in S, normGradSqFun g f x ∂μ) ≤ 4 * A * L + D * μ.real S at he
  calc
    _ ≤ (4 * A * L + D * μ.real S) / μ.real S :=
      div_le_div_of_nonneg_right he hsp.le
    _ = 4 * A * (μ.real B / μ.real S) * (L / μ.real B) + D := by
      field_simp [hsp.ne', hbp.ne']
    _ ≤ 4 * A * V * (L / μ.real B) + D := by
      have hscaled : 4 * A * (μ.real B / μ.real S) ≤ 4 * A * V :=
        mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4 * A by positivity)
      have hL : 0 ≤ L / μ.real B :=
        div_nonneg (integral_nonneg fun x => abs_nonneg (laplacian (LeviCivita g) g f x)) hbp.le
      exact add_le_add (mul_le_mul_of_nonneg_right hscaled hL) le_rfl
end DifferentialGeometry
