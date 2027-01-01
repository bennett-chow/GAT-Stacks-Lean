/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Measure.GoodHarmonicGradientCurve
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientCurveDefect
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PoleCalibrationFromIncrements
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Tactic

/-! Actual calibrated remote poles constructed from the original harmonic function. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A harmonic function on a buffered complete-manifold ball supplies actual
remote poles. Calibration, remoteness and base excess are conclusions from
its actual gradient bound and spatial unit-gradient defect integral. -/
theorem exists_calibrated_remote_poles_of_harmonic_gradient_defect
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {ρ L C R ε : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hR : 3 * (ρ + C * L) < R) (hε : 0 ≤ ε)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g o R))
    (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g f x = 0)
    (hgrad : ∀ x ∈ riemannianBallOf g o R,
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ C)
    (herror : ((riemannianVolumeMeasure I M g) (riemannianBallOf g o ρ))⁻¹ *
      ENNReal.ofReal (2 * L) *
      (∫⁻ y in riemannianBallOf g o R,
        ‖g.inner y (gradFun g f y) (gradFun g f y) - 1‖ₑ
          ∂riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal ε) :
    ∃ qMinus qPlus : M,
      qMinus ∈ riemannianClosedBallOf g o (ρ + C * L) ∧
      qPlus ∈ riemannianClosedBallOf g o (ρ + C * L) ∧
      |f o - f qMinus - (riemannianEDistOf g qMinus o).toReal| ≤
        ε + (C + 1) * ρ + (C - 1) * C * L ∧
      |f qPlus - f o - (riemannianEDistOf g qPlus o).toReal| ≤
        ε + (C + 1) * ρ + (C - 1) * C * L ∧
      L - ε - C * ρ ≤ C * (riemannianEDistOf g qMinus o).toReal ∧
      L - ε - C * ρ ≤ C * (riemannianEDistOf g qPlus o).toReal ∧
      (riemannianEDistOf g qMinus o).toReal +
        (riemannianEDistOf g qPlus o).toReal -
        (riemannianEDistOf g qMinus qPlus).toReal ≤
          2 * C * ρ + 2 * (C ^ 2 - 1) * L + 2 * ε := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let r := ρ + C * L
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hr : 0 < r := add_pos_of_pos_of_nonneg hρ (mul_nonneg hC0 hL)
  have hrR : r < R := by linarith
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hKU : riemannianClosedBallOf g o r ⊆ riemannianBallOf g o R :=
    fun _ hx => hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR) |>.mpr hrR)
  obtain ⟨γ, hγ0, hγ, hstay, hvel, _, hcost⟩ :=
    exists_harmonic_gradient_curve_with_small_unit_defect g o
      (hg.closedEBall_isCompact o r) hU hKU hf hΔ hC0 hgrad hρ hL (le_refl r)
  have hcostε := hcost.trans herror
  have hneg : (-L : ℝ) ∈ Icc (-L) L := ⟨le_rfl, by linarith⟩
  have hzero : (0 : ℝ) ∈ Icc (-L) L := ⟨neg_nonpos.mpr hL, hL⟩
  have hpos : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
  have hincrement (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (-L) L) :
      |f (γ b) - f (γ a) - (b - a)| ≤ ε := by
    have hh := enorm_scalar_increment_sub_time_le_gradient_defect g hU hf
      (hγ.of_le (by simp)) hab (fun _ ht => hKU (hstay (hsub ht)))
      (fun t ht => hvel t (hsub ht))
    have hb := hh.trans ((lintegral_mono_set hsub).trans hcostε)
    rw [Real.enorm_eq_ofReal_abs] at hb
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp hb
  have hminus : |f (γ 0) - f (γ (-L)) - L| ≤ ε := by
    simpa only [zero_sub, neg_neg] using
      hincrement (-L) 0 (neg_nonpos.mpr hL) (Icc_subset_Icc le_rfl hL)
  have hplus : |f (γ L) - f (γ 0) - L| ≤ ε := by
    simpa only [sub_zero] using
      hincrement 0 L hL (Icc_subset_Icc (neg_nonpos.mpr hL) le_rfl)
  have hlip {x y : M} (hx : x ∈ riemannianClosedBallOf g o r)
      (hy : y ∈ riemannianClosedBallOf g o r) : |f y - f x| ≤ C * dist x y := by
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hr.le hR
      (hf.of_le (by simp)) (K := ⟨C, hC0⟩) hgrad hx hy
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top g x y) ENNReal.coe_ne_top) hh
    simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hh'
    change |f y - f x| ≤ dist x y * C at hh'
    simpa only [mul_comm] using hh'
  have ho : o ∈ riemannianClosedBallOf g o r := by
    change riemannianEDistOf g o o ≤ ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact bot_le
  have hbase : |f o - f (γ 0)| ≤ C * ρ := by
    have hh := hlip (hstay hzero) ho
    have hd : dist (γ 0) o ≤ ρ := by
      rw [dist_comm]
      exact (ENNReal.toReal_lt_of_lt_ofReal hγ0).le
    exact hh.trans (mul_le_mul_of_nonneg_left hd hC0)
  have hdist {x : M} (hx : x ∈ riemannianClosedBallOf g o r) : dist x o ≤ r := by
    rw [dist_comm]
    exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx)
      (ENNReal.toReal_ofReal hr.le).le
  refine ⟨γ (-L), γ L, hstay hneg, hstay hpos, ?_⟩
  exact Metric.calibrated_poles_of_almost_unit_increments f o (γ 0) (γ (-L)) (γ L)
    hC hL hρ.le hbase hminus hplus (hdist (hstay hneg)) (hdist (hstay hpos))
    ((le_abs_self _).trans (hlip (hstay hneg) ho))
    (by simpa only [dist_comm] using (le_abs_self _).trans (hlip ho (hstay hpos)))
    ((le_abs_self _).trans (hlip (hstay hneg) (hstay hpos)))
end DifferentialGeometry
