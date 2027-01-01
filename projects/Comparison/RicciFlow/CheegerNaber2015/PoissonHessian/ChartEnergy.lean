/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartMeasure
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicRemainder
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.Area
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmoothTransfer

/-! # Transferring intrinsic mean energy to smaller Euclidean test balls -/

noncomputable section
open Manifold Metric Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Operator Geometry.Curvature
  Integral.Measure HarmonicRadius Tensor0SBundle Geometry.Riemannian.BonnetMyers

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle (𝓡 n) M)]
local notation "Xn" => Coordinates n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bishop's upper volume bound and Euclidean scaling compare an intrinsic ball and a coordinate
test ball at comparable radii. Their centers need not agree. -/
theorem intrinsic_volume_le_euclidean_ball (hn : 0 < n) {g : SmoothRiemannianMetric (𝓡 n) M}
    (hg : RiemannianMetricComplete g) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) (x : M)
    (a : Xn) {r s d : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hd : 0 ≤ d) (hrs : r ≤ d * s) :
    riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g x r) ≤
      ENNReal.ofReal (Real.exp (n - 1 : ℕ) * d ^ n) * volume (ball a s) := by
  apply (volume_ball_le_euclidean_pow_of_unit_ricci_deficit hn g hg hRic x hr hr1).trans
  rw [Measure.addHaar_ball_of_pos volume a hs,finrank_euclideanSpace_fin,
    euclidean_volume_unit_ball_eq_ofReal_model n hn,
    ← ENNReal.ofReal_mul (pow_nonneg hs.le n),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := pow_le_pow_left₀ hr.le hrs n
  rw [mul_pow] at h
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg (euclideanUnitBallVolume_pos n).le
    (Real.exp_pos _).le)).trans_eq (by ring)

/-- Positive finite mass makes a real mean energy bound equivalent to its measure inequality. -/
theorem lintegral_le_of_mean_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) {f : X → ℝ} (hf : IntegrableOn f S μ) (hn : 0 ≤ᵐ[μ.restrict S] f)
    (h₀ : μ S ≠ 0) (ht : μ S ≠ ⊤) {A : ℝ} (hA : (⨍ z in S, f z ∂μ) ≤ A) :
    (∫⁻ z in S, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal A * μ S := by
  apply (ENNReal.div_le_iff h₀ ht).mp
  rw [← ofReal_setAverage hf hn]
  exact ENNReal.ofReal_le_ofReal hA

omit [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
/-- Lower chart density and a comparable-volume enclosure give a normalized Euclidean energy
bound, at the same original points as the intrinsic integrand. -/
theorem chart_mean_le_of_intrinsic_lintegral {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {m L t : ℝ} {φ : OpenPartialHomeomorph Xn M} (h : IsEllipticChart g m L o t φ)
    {a : Xn} {s : ℝ} (hs : 0 < s) (hsub : ball a s ⊆ ball 0 t) {B : Set M}
    (hencl : φ '' ball a s ⊆ B) (f : M → ℝ) (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hμ : riemannianVolumeMeasure (𝓡 n) M g B ≤ ENNReal.ofReal D * volume (ball a s))
    (hI : (∫⁻ y in B, ENNReal.ofReal (f y) ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
      ENNReal.ofReal A * riemannianVolumeMeasure (𝓡 n) M g B)
    (hi : IntegrableOn (f ∘ φ) (ball a s) volume) :
    (⨍ z in ball a s, f (φ z)) ≤ (A * D) / m ^ n := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let S := ball a s
  have hS0 : volume S ≠ 0 := (measure_ball_pos volume a hs).ne'
  have hSf : volume S ≠ ⊤ := measure_ball_lt_top.ne
  have him := chart_lintegral_bounds h.ellipticity isOpen_ball isOpen_ball.measurableSet hsub
    (h.chart.smooth.of_le (by simp)) (φ.injOn.mono (hsub.trans h.chart.source_subset))
    (fun x => ENNReal.ofReal (f x)) hc.measurable.ennreal_ofReal.aemeasurable
  have hm : 0 < m ^ n := pow_pos h.ellipticity.lower_pos _
  have hmE : ENNReal.ofReal (m ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have H := him.1.trans ((lintegral_mono_set hencl).trans (hI.trans (mul_le_mul' le_rfl hμ)))
  have HD : ENNReal.ofReal (A*D) = ENNReal.ofReal A * ENNReal.ofReal D := ENNReal.ofReal_mul hA
  have H' : (∫⁻ z in S, ENNReal.ofReal (f (φ z))) ≤
      (ENNReal.ofReal (A*D) / ENNReal.ofReal (m^n)) * volume S := by
    rw [ENNReal.div_eq_inv_mul,mul_assoc,← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hmE) (Or.inl ENNReal.ofReal_ne_top)]
    rw [HD,mul_assoc]
    rw [mul_comm _ (ENNReal.ofReal (m ^ n))]
    exact H
  have hdiv := (ENNReal.div_le_iff hS0 hSf).mpr H'
  change (∫⁻ z in ball a s, ENNReal.ofReal ((f ∘ φ) z)) / volume (ball a s) ≤ _ at hdiv
  rw [← ofReal_setAverage hi (Filter.Eventually.of_forall (fun z => hf (φ z))),
    ← ENNReal.ofReal_div_of_pos hm] at hdiv
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hA hD) hm.le)).mp hdiv

end DifferentialGeometry.PoissonHessian
