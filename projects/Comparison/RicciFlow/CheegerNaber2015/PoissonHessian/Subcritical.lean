/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.BallEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import Mathlib.MeasureTheory.Integral.Average

/-! # Theorem 7.20 for bounded Poisson solutions and powers through two -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Analysis

/-- A single dimension-only constant works throughout the range from zero to two. -/
def subquadraticFactor (n : ℕ) : ℝ :=
  1 + ballEnergyFactor n * (hyperbolicRadialVolume 1 (n-1) 2 / hyperbolicRadialVolume 1 (n-1) 1)

theorem subquadraticFactor_pos {n : ℕ} (hn : 0 < n) : 0 < subquadraticFactor n := by
  unfold subquadraticFactor
  have hp := hyperbolicRadialVolume_pos (d := n-1) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<2)
  have hp' := hyperbolicRadialVolume_pos (d := n-1) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1)
  have he := ballEnergyFactor_nonneg hn
  positivity

theorem sqrt_rpow_le_one_add {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q ≤ 2) :
    Real.sqrt a ^ q ≤ 1+a := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
  rcases le_total a 1 with h|h
  · exact (Real.rpow_le_one ha h (by positivity)).trans (by linarith)
  · exact (Real.rpow_le_self_of_one_le h (by linarith)).trans (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

/-- A solution and its Laplacian bounded by one on the double ball have bounded mean Hessian
power on the unit ball through the integrated Bochner endpoint. A lower Ricci bound on the
double ball suffices, with no noncollapsing constant. -/
theorem unit_mean_hessian_le_of_exponent_le_two
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) (hRic : ricciBoundedBelowOn g (riemannianBallOf g p 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ∞ u (riemannianBallOf g p 2))
    (habs : ∀ x ∈ riemannianBallOf g p 2, |u x| ≤ 1)
    (hΔ : ∀ x ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g u x| ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2) :
    (⨍ x in riemannianBallOf g p 1,
      Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) ^ q ∂riemannianVolumeMeasure I M g) ≤
      subquadraticFactor (Module.finrank ℝ E) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let n := Module.finrank ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := riemannianBallOf g p 1
  let U := riemannianBallOf g p 2
  let L := riemannianClosedBallOf g p (7/4)
  let Hf (x : M) := normSq0S g x 2 (hessTensorAt g u x)
  let Q (x : M) := Real.sqrt (Hf x) ^ q
  let D := hyperbolicRadialVolume 1 (n-1) 2 / hyperbolicRadialVolume 1 (n-1) 1
  have hD : 0 ≤ D := (div_pos (hyperbolicRadialVolume_pos zero_le_one (by norm_num))
    (hyperbolicRadialVolume_pos zero_le_one zero_lt_one)).le
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hL : IsCompact L := hg.closedEBall_isCompact _ _
  have hLU : L ⊆ U := fun x hx =>
    (show riemannianEDistOf g p x ≤ ENNReal.ofReal (7/4) from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 7/4)).mpr
        (by norm_num : (7/4:ℝ)<2))
  have hBL : B ⊆ L := fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le.trans
    (ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)≤7/4))
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg p (by norm_num : (0:ℝ)<1)
  have hmassU := riemannianBall_volume_ne_zero_ne_top g hg p (by norm_num : (0:ℝ)<2)
  have hvol := riemannianBallOf_volume_le_hyperbolic_ratio g hg p zero_le_one
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤2)
    (by simpa only [one_pow,neg_one_mul,mul_neg_one] using hRic)
  have hvr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass.2) hvol
  change (μ U).toReal ≤ (ENNReal.ofReal D * μ B).toReal at hvr
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD] at hvr
  have hvm : μ.real L ≤ D * μ.real B := (measureReal_mono hLU hmassU.2).trans hvr
  have he := unit_hessian_energy_le hg hn p hRic hu habs hΔ
  have he' := he.trans (mul_le_mul_of_nonneg_left hvm (ballEnergyFactor_nonneg (by omega : 0<n)))
  have hH : ContinuousOn Hf L := fun x hx =>
    (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hu (hLU hx)).continuousWithinAt
  have hQ : ContinuousOn Q L := (Real.continuous_rpow_const hq).comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn hH)
  have hi := (hH.integrableOn_compact (μ := μ) hL).mono_set hBL
  have hqint := (hQ.integrableOn_compact (μ := μ) hL).mono_set hBL
  have hconst : IntegrableOn (fun _ : M => (1:ℝ)) B μ := integrableOn_const hmass.2
  have hpoint := setIntegral_mono_on hqint (hconst.add hi) hB.measurableSet
    (fun x _ => sqrt_rpow_le_one_add (normSq0S_nonneg g x 2 _) hq hq')
  change (∫ x in B, Q x ∂μ) ≤ ∫ x in B, 1 + Hf x ∂μ at hpoint
  rw [integral_add hconst hi,setIntegral_const,smul_eq_mul,mul_one] at hpoint
  change (∫ x in B, Hf x ∂μ) ≤ ballEnergyFactor n * (D * μ.real B) at he'
  have hμpos : 0 < μ.real B := ENNReal.toReal_pos hmass.1 hmass.2
  rw [setAverage_eq,smul_eq_mul]
  change (μ.real B)⁻¹ * (∫ x in B, Q x ∂μ) ≤ 1 + ballEnergyFactor n * D
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hμpos).mpr
  linarith only [hpoint,he']

end DifferentialGeometry.PoissonHessian
