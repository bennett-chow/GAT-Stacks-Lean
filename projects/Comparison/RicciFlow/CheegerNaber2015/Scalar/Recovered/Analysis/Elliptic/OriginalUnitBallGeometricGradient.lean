/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.RicciRecenterMass
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.UnitBallGeometricEnergyExcess
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalBochnerSubsolution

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

/-- The original B2 squared error gives a sharp gradient bound on the full
unit ball. Every point uses an actual rescaled metric and a two-step midpoint
volume comparison inside the original Ricci domain. -/
theorem normGradSq_le_one_add_original_error_on_unit_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ : ℝ} (hδ : 0 < δ)
    (hδsmall : (1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))) * δ ≤ 1)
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
    let K := 1 + Real.sqrt (ricciRecenterMassBound (Module.finrank ℝ E))
    ∀ x ∈ riemannianBallOf g o 1, normGradSqFun g u x ≤ 1 +
      2 * ricciMoserMeanValueBound (Module.finrank ℝ E) (1 / 4) (1 / 2)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ)) S * (K * δ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let Q := ricciRecenterMassBound (Module.finrank ℝ E)
  have hQ : 0 < Q := ricciRecenterMassBound_pos _
  let K := 1 + Real.sqrt Q
  have hK : 1 ≤ K := le_add_of_nonneg_right (Real.sqrt_nonneg Q)
  have hδK : δ ≤ K * δ := le_mul_of_one_le_left hδ.le hK
  have hδ1 : δ ≤ 1 := hδK.trans hδsmall
  have hKd : 0 < K * δ := hδ.trans_le hδK
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 2))
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m * δ)) := by
    simpa only [m, mul_neg] using! hRic
  have hRic1 : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-m) := by
    intro x hx v
    have hh := hRic' x hx v
    have hcoef : -m ≤ -(m * δ) := neg_le_neg (mul_le_of_le_one_right hm hδ1)
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g x v)).trans hh
  have hball (p q : M) (r : ℝ) : q ∈ riemannianBallOf g p r ↔ dist p q < r := by
    change edist p q < ENNReal.ofReal r ↔ _
    rw [edist_lt_ofReal]
  dsimp only
  intro x hx
  have hx1 : dist o x < 1 := (hball o x 1).mp hx
  have hsub : riemannianBallOf g x 1 ⊆ riemannianBallOf g o 2 := by
    intro y hy
    apply (hball o y 2).mpr
    have ht := dist_triangle o x y
    have hy' := (hball x y 1).mp hy
    linarith
  have hKU : riemannianClosedBallOf g x (1 / 4) ⊆ riemannianBallOf g o 2 := by
    intro y hy
    apply hsub
    apply (hball x y 1).mpr
    have hy' : dist x y ≤ 1 / 4 := by
      change edist x y ≤ ENNReal.ofReal (1 / 4 : ℝ) at hy
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hy
    linarith
  have hmass := riemannianBall_two_mass_le_recenter_quarter_mass g hg (by omega) o x hx hRic1
  have herr : (∫ y in riemannianClosedBallOf g x (1 / 4), (normGradSqFun g u y - 1) ^ 2 ∂μ) ≤
      (K * δ) ^ 2 * μ.real (riemannianBallOf g x (1 / 4)) := by
    have hsmall := (setIntegral_mono_set hGi (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hKU)).trans hG
    have hv := mul_le_mul_of_nonneg_left hmass (sq_nonneg δ)
    have hKsq : Q ≤ K ^ 2 := by
      have hs := Real.sq_sqrt hQ.le
      have hs0 := Real.sqrt_nonneg Q
      dsimp only [K]
      nlinarith
    have hlast := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKsq (sq_nonneg δ))
      (measureReal_nonneg : 0 ≤ μ.real (riemannianBallOf g x (1 / 4)))
    have he : δ ^ 2 * (Q * μ.real (riemannianBallOf g x (1 / 4))) ≤
        (K * δ) ^ 2 * μ.real (riemannianBallOf g x (1 / 4)) := by
      nlinarith only [hlast]
    exact hsmall.trans (hv.trans he)
  have hΔ (y : M) (hy : y ∈ riemannianBallOf g x 1) :
      -(2 * m * δ) * normGradSqFun g u y ≤
        laplacian (LeviCivita g) g (normGradSqFun g u) y := by
    simpa only [mul_assoc] using
      laplacian_normGradSq_ge_of_contMDiffOn_harmonic g hU hu hharm hRic' (hsub hy)
  have hh := energy_excess_at_center_of_unit_ricci_ball g hg hn x
    (κ := 2 * m * δ) (A := 2 * m) (by positivity) (by positivity)
    hKd hδsmall (mul_le_mul_of_nonneg_left hδK (by positivity))
    (fun y hy v => hRic1 y (hsub hy) v) ((contMDiffOn_inner_gradFun g hU hu hu).mono hsub)
    (fun y _ => normGradSqFun_nonneg g u y) hΔ herr
  simpa only [show 2 * m / 2 = m by ring] using! hh
end DifferentialGeometry
