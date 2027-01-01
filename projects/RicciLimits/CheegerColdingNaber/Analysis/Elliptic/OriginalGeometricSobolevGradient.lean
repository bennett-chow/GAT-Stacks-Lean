/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalRicciGeometricEnergyExcess
import CheegerColdingNaber.Geometry.Comparison.RicciHalfBallMass
import CheegerColdingNaber.Analysis.Elliptic.LocalBochnerSubsolution

/-! Original-ball squared error gives sharp gradient excess from local Ricci geometry alone. -/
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

/-- Original B2 squared error and small Ricci alone give a sharp gradient
bound on every strictly smaller half-ball, after an explicit dimension-only
error normalization. No Sobolev, mean-value or gradient bound is supplied. -/
theorem normGradSq_le_one_add_original_error_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hδ : 0 < δ)
    (hδsmall : Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      4 ^ Module.finrank ℝ E) * δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hharm : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (hGi : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (hG : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) :
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    let K := Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      4 ^ Module.finrank ℝ E)
    ∀ x ∈ riemannianBallOf g o a, normGradSqFun g u x ≤ 1 +
      2 * ricciMoserMeanValueBound (Module.finrank ℝ E) a b
        (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S * (K * δ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let D := Real.exp (2 * m) * 4 ^ Module.finrank ℝ E
  let K := Real.sqrt D
  let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
  have hD : 1 ≤ D := by
    have he : 1 ≤ Real.exp (2 * m) := Real.one_le_exp_iff.mpr (by positivity)
    have hp : (1 : ℝ) ≤ 4 ^ Module.finrank ℝ E := one_le_pow₀ (by norm_num)
    dsimp only [D]
    nlinarith
  have hK : 1 ≤ K := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
  have hδK : δ ≤ K * δ := le_mul_of_one_le_left hδ.le hK
  have hδ1 : δ ≤ 1 := hδK.trans hδsmall
  have hKd : 0 < K * δ := hδ.trans_le hδK
  have hb2 : b < 2 := hb.trans_lt (by norm_num)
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
      (by norm_num : (0 : ℝ) < 2)).mpr hb2)
  have hmass := riemannianBall_two_mass_le_half_mass g hg (by omega) o hRic1
  have herr : (∫ x in riemannianClosedBallOf g o b, (normGradSqFun g u x - 1) ^ 2 ∂μ) ≤
      (K * δ) ^ 2 * μ.real (riemannianBallOf g o (1 / 2)) := by
    have hsmall := (setIntegral_mono_set hGi (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hKU)).trans hG
    have hv := mul_le_mul_of_nonneg_left hmass (sq_nonneg δ)
    have hKsq : K ^ 2 = D := Real.sq_sqrt (le_trans (by norm_num) hD)
    have he : δ ^ 2 * (D * μ.real (riemannianBallOf g o (1 / 2))) =
        (K * δ) ^ 2 * μ.real (riemannianBallOf g o (1 / 2)) := by rw [mul_pow, hKsq]; ring
    exact hsmall.trans (hv.trans_eq he)
  have hΔ (x : M) (hx : x ∈ riemannianBallOf g o 2) :
      -(2 * m * δ) * normGradSqFun g u x ≤
        laplacian (LeviCivita g) g (normGradSqFun g u) x := by
    simpa only [mul_assoc] using
      laplacian_normGradSq_ge_of_contMDiffOn_harmonic g hU hu hharm hRic' hx
  have hh := energy_excess_le_of_local_ricci g hg hn o ha hab hb
    (κ := 2 * m * δ) (A := 2 * m) (by positivity) (by positivity)
    hKd hδsmall (mul_le_mul_of_nonneg_left hδK (by positivity))
    hRic1 (contMDiffOn_inner_gradFun g hU hu hu)
    (fun x _ => normGradSqFun_nonneg g u x) hΔ herr
  simpa only [show (2 : ℝ) * (2 * m) = 4 * m by ring] using! hh
end DifferentialGeometry
