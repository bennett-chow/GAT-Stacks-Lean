/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.RescaledTube
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.LocalCurvature
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius

/-! # The curvature measure at the genuine elliptic harmonic radius -/

noncomputable section
open Bundle Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure HarmonicRadius
  RegularityScale Analysis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}

/-- A Hilbert–Schmidt bound on the genuine Ricci tensor supplies the
one-sided quadratic bound used in the volume and cutoff estimates. -/
theorem ricciLower_of_hilbertSchmidt_bound (g : SmoothRiemannianMetric (𝓡 n) M) {N : ℝ}
    (h : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ N) :
    ricciBoundedBelowOn g univ (-N) := by
  intro y _ v
  have hh := abs_apply_le_norm0S g y 2 (metricRicciAt g y) (vec2 (I := 𝓡 n) (x := y) v v)
  rw [metricRicciAt_apply_eq_ricciTensor] at hh
  simp only [Fin.prod_univ_two, vec2, ite_self, Real.mul_self_sqrt (metric_inner_self_nonneg g y v)]
    at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_right (h y) (metric_inner_self_nonneg g y v))
  linarith [(abs_le.mp hb).1]

theorem chartCurvatureMomentConstant_nonneg (hn : 2 ≤ n) (m L : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ chartCurvatureMomentConstant n m L N := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hκ : 0 ≤ (n : ℝ) - 1 := by linarith
  have hP := coordinatePoissonBound_nonneg n m L hN
  have hL := coordinateGradientBound_nonneg n m
  have hD := (ricci_cutoff_bound_pos (by omega : 0 < n)).le
  have hV := (unitDoublingFactor_pos hn).le
  unfold chartCurvatureMomentConstant finiteEnergyMomentBound poissonHessianConstant
  positivity

def harmonicInteriorFactor (m : ℝ) := 1 + m⁻¹

theorem harmonicInteriorFactor_ge_one {m : ℝ} (hm : 0 < m) : 1 ≤ harmonicInteriorFactor m :=
  le_add_of_nonneg_right (inv_nonneg.mpr hm.le)

variable [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local charge on a ball selected by the actual capped, rescaled chart supremum. -/
theorem lintegral_curvature_of_elliptic_radius (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1))) {m L N : ℝ} (hm : 0 < m)
    (hN : 0 ≤ N) (o : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hρ : ENNReal.ofReal (2 * R) <
      cappedInteriorRadius (ellipticHarmonicRadius g m L) (harmonicInteriorFactor m) o)
    (hRicN : ∀ y ∈ riemannianBallOf g o (2 * R),
      Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ N) :
    ∫⁻ y in riemannianBallOf g o R, ENNReal.ofReal (riemannCurvatureNorm g y ^ q)
        ∂riemannianVolumeMeasure (𝓡 n) M g ≤
      ENNReal.ofReal (chartCurvatureMomentConstant n m L N) * ENNReal.ofReal (R ^ (-(2*q))) *
        riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g o R) := by
  let a := harmonicInteriorFactor m
  let r := (2 * R) * a
  have ha : 1 ≤ a := harmonicInteriorFactor_ge_one hm
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hr : 0 < r := mul_pos (by linarith) ha0
  have hf := (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr ha0).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hρ
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * R)] at hf
  change ENNReal.ofReal r < min 1 (ellipticHarmonicRadius g m L o) at hf
  have hs : r < 1 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mp
    (by simpa only [ENNReal.ofReal_one] using (lt_min_iff.mp hf).1)
  have hRr : R ≤ r := by dsimp only [r]; nlinarith [mul_le_mul_of_nonneg_left ha hR.le]
  have hbuf : 2 * R < m * r := by dsimp only [r, a, harmonicInteriorFactor]; field_simp; nlinarith
  obtain ⟨φ, he⟩ := hasEllipticChart_of_lt_radius hr (lt_min_iff.mp hf).2
  have hh := he.chart.integral_scaled_curvature_rpow hn he.ellipticity hg hRic hR hRr hs.le hbuf
    hN hRicN hq hq2
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let B := riemannianBallOf g o R
  let K := riemannianClosedBallOf g o R
  let C := chartCurvatureMomentConstant n m L N
  let f (y : M) := riemannCurvatureNorm g y ^ q
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hBK : B ⊆ K := fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le
  have hBfin : μ B ≠ ⊤ := ((measure_mono hBK).trans_lt hK.measure_lt_top).ne
  have hc : Continuous f := (continuous_riemannCurvatureNorm g).rpow_const (fun _ => Or.inr hq)
  have hI : IntegrableOn f B μ := (hc.continuousOn.integrableOn_compact hK).mono_set hBK
  have hf0 : 0 ≤ᵐ[μ.restrict B] f :=
    .of_forall fun y => Real.rpow_nonneg (riemannCurvatureNorm_nonneg g y) _
  have hC : 0 ≤ C := chartCurvatureMomentConstant_nonneg hn m L hN
  have hscl : (R ^ 2) ^ q = R ^ (2 * q) := (Real.rpow_natCast_mul hR.le 2 q).symm
  simp only [Real.mul_rpow (sq_nonneg R) (riemannCurvatureNorm_nonneg g _), hscl] at hh
  rw [integral_const_mul] at hh
  change R ^ (2 * q) * (∫ y in B, f y ∂μ) ≤ C * μ.real B at hh
  have hb : (∫ y in B, f y ∂μ) ≤ C * R ^ (-(2*q)) * μ.real B := by
    rw [Real.rpow_neg hR.le, mul_right_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mpr (by simpa only [mul_comm] using hh)
  change ∫⁻ y in B, ENNReal.ofReal (f y) ∂μ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hf0]
  apply (ENNReal.ofReal_le_ofReal hb).trans_eq
  rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hR.le _)), ENNReal.ofReal_mul hC,
    measureReal_def, ENNReal.ofReal_toReal hBfin]

end DifferentialGeometry
