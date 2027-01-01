/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciGeometricMeanValue
import RicciFlow.Geometry.Comparison.RiemannianBallVolume
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.SmoothPositiveEnergySubsolution

/-! A positive-part mean-value estimate from the actual squared energy error. -/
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

/-- Actual squared excess on an interior half-ball and a small potential give
a pointwise sharp energy bound from local Ricci geometry alone. -/
theorem energy_excess_le_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b κ A δ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : κ ≤ A * δ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {e : M → ℝ} (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (riemannianBallOf g o 2))
    (he0 : ∀ x ∈ riemannianBallOf g o 2, 0 ≤ e x)
    (hΔ : ∀ x ∈ riemannianBallOf g o 2, -κ * e x ≤ laplacian (LeviCivita g) g e x)
    (herr : (∫ y in riemannianClosedBallOf g o b, (e y - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 *
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))) :
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    ∀ x ∈ riemannianBallOf g o a, e x ≤ 1 +
      2 * ricciMoserMeanValueBound (Module.finrank ℝ E) a b (2 * A) S * δ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
  let V := μ.real (riemannianBallOf g o (1 / 2))
  have hhalf := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
  have hVpos : 0 < V := ENNReal.toReal_pos hhalf.1 hhalf.2
  have hb2 : b < 2 := hb.trans_lt (by norm_num)
  have hV : μ.real (riemannianClosedBallOf g o b) ≤ V := by
    have he := riemannianClosedBallOf_volume_eq_ball g hg o (by norm_num : (0 : ℝ) < 1 / 2)
    have hsub : riemannianClosedBallOf g o b ⊆ riemannianClosedBallOf g o (1 / 2) := by
      intro x hx
      exact hx.trans (ENNReal.ofReal_le_ofReal hb)
    have hfin : μ (riemannianClosedBallOf g o (1 / 2)) ≠ ⊤ := by
      change riemannianVolumeMeasure I M g _ ≠ ⊤
      rw [he]
      exact hhalf.2
    have hh := measureReal_mono hsub hfin
    simpa only [Measure.real, μ, V, he] using! hh
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g o b
  let f := fun x => δ + Real.smoothPositiveProfile δ (e x - 1)
  let C := ricciMoserMeanValueBound (Module.finrank ℝ E) a b (2 * A) S
  have hC : 0 < C := Real.exp_pos _
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 2))
  have hK : IsCompact K := hg.closedEBall_isCompact o b
  have hKU : K ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr hb2)
  obtain ⟨hf, hfp, hfΔ⟩ := smooth_positive_energy_subsolution g hU he he0
    hδ le_rfl hδ1 hκ hA hκδ hΔ
  have hfi : IntegrableOn (fun x => f x ^ 2) K μ :=
    ((hf.continuousOn.mono hKU).pow 2).integrableOn_compact hK
  have hei : IntegrableOn (fun x => (e x - 1) ^ 2) K μ :=
    (((he.continuousOn.mono hKU).sub continuousOn_const).pow 2).integrableOn_compact hK
  have hci : IntegrableOn (fun _ : M => 2 * δ ^ 2) K μ := continuousOn_const.integrableOn_compact hK
  have hmass : (∫ x in K, f x ^ 2 ∂μ) ≤ 4 * δ ^ 2 * V := by
    have hh := setIntegral_mono_on hfi ((hei.const_mul 2).add hci) hK.measurableSet
      (fun x _ => Real.smoothPositiveProfile_add_sq_le hδ (δ := δ) (e x - 1))
    simp only [Pi.add_apply] at hh
    rw [integral_add (hei.const_mul 2) hci, integral_const_mul, integral_const,
      Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hh
    change (∫ x in K, f x ^ 2 ∂μ) ≤
      2 * (∫ x in K, (e x - 1) ^ 2 ∂μ) + μ.real K * (2 * δ ^ 2) at hh
    have hvol := mul_le_mul_of_nonneg_left hV (sq_nonneg δ)
    change (∫ x in K, (e x - 1) ^ 2 ∂μ) ≤ δ ^ 2 * V at herr
    change δ ^ 2 * μ.real K ≤ δ ^ 2 * V at hvol
    nlinarith only [hh, herr, hvol]
  have hmassnorm : (∫ x in K, f x ^ 2 ∂μ) / V ≤ 4 * δ ^ 2 :=
    (div_le_iff₀ hVpos).mpr (by nlinarith only [hmass])
  have hsqrt : Real.sqrt (4 * δ ^ 2) = 2 * δ := by
    rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hbound := le_sqrt_normalized_integral_sq_of_local_ricci
    g hg hn o ha hab hb (mul_nonneg (by norm_num) hA) hRic hf hfp hfΔ
  dsimp only
  intro x hx
  have hfx := hbound x hx
  change f x ≤ C * ((∫ y in K, f y ^ 2 ∂μ) / V) ^ (1 / (2 : ℝ)) at hfx
  rw [← Real.sqrt_eq_rpow] at hfx
  have hfx' := hfx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmassnorm) hC.le)
  rw [hsqrt] at hfx'
  have herror := (abs_le.mp (Real.smoothPositiveProfile_error hδ (e x - 1))).1
  have hmax := le_max_left (e x - 1) 0
  have hexcess : e x ≤ 1 + f x := by
    dsimp only [f]
    linarith only [herror, hmax]
  change e x ≤ 1 + 2 * C * δ
  nlinarith only [hexcess, hfx']
end DifferentialGeometry
