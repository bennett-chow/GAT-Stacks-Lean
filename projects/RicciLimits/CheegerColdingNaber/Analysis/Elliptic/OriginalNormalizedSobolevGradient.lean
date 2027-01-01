/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.NormalizedSobolevEnergyExcess
import CheegerColdingNaber.Analysis.Elliptic.LocalBochnerSubsolution

/-! Original-ball squared error gives sharp gradient excess, with explicit Sobolev input. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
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

/-- The original squared error and small Ricci lower bound give a pointwise
sharp gradient-energy excess. The Sobolev inequality remains a separate,
visible hypothesis; no pointwise gradient or Hessian bound is assumed. -/
theorem normGradSq_le_one_add_original_error_of_normalized_sobolev
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b δ S : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (hSob : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ riemannianBallOf g o 2 →
      (∫ x, |ψ x| ^ (2 * parabolicMoserGain (Module.finrank ℝ E))
        ∂riemannianVolumeMeasure I M g) ^ (1 / parabolicMoserGain (Module.finrank ℝ E)) ≤
        (S * ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) ^
          (1 / parabolicMoserGain (Module.finrank ℝ E) - 1)) *
          ((∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) +
          ∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hharm : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (hGi : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (hG : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) :
    ∀ x ∈ riemannianBallOf g o a, normGradSqFun g u x ≤ 1 +
      2 * ricciMoserMeanValueBound (Module.finrank ℝ E) a b
        (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S * δ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 2))
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m * δ)) := by
    simpa only [m, mul_neg] using! hRic
  have hRic1 : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-m) := by
    intro x hx v
    have hh := hRic' x hx v
    have hcoef : -m ≤ -(m * δ) := neg_le_neg (mul_le_of_le_one_right hm hδ1)
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g x v)).trans hh
  have hKU : riemannianClosedBallOf g o b ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr hb)
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)
  have hV : μ.real (riemannianClosedBallOf g o b) ≤ μ.real (riemannianBallOf g o 2) :=
    measureReal_mono hKU hmass.2
  have herr : (∫ x in riemannianClosedBallOf g o b, (normGradSqFun g u x - 1) ^ 2 ∂μ) ≤
      δ ^ 2 * μ.real (riemannianBallOf g o 2) :=
    (setIntegral_mono_set hGi (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hKU)).trans hG
  have hΔ (x : M) (hx : x ∈ riemannianBallOf g o 2) :
      -(2 * m * δ) * normGradSqFun g u x ≤
        laplacian (LeviCivita g) g (normGradSqFun g u) x := by
    simpa only [mul_assoc] using
      laplacian_normGradSq_ge_of_contMDiffOn_harmonic g hU hu hharm hRic' hx
  have hh := energy_excess_le_of_normalized_local_sobolev g hg hn o ha hab hb
    (κ := 2 * m * δ) (A := 2 * m) (by positivity) (by positivity) hδ hδ1 le_rfl hS
    (ENNReal.toReal_pos hmass.1 hmass.2)
    hRic1 hSob (contMDiffOn_inner_gradFun g hU hu hu)
    (fun x _ => normGradSqFun_nonneg g u x) hΔ hV herr
  simpa only [show (2 : ℝ) * (2 * m) = 4 * m by ring] using! hh
end DifferentialGeometry
