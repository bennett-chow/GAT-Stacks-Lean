/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.SelectedTimeAverages
import RicciFlow.Geometry.Operator.ScalarDefectRegularity
import RicciFlow.CheegerJiangNaber.Sharp.Conclusions

/-! The five frozen Poisson outputs on the source ball follow from the
selected-time estimates and an explicit preliminary distance approximation.
The geometric heat-to-cone approximation is not supplied by this transfer. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ProbabilityTheory ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure
open RicciFlow.Geometry.Operator

/-- A common positive coefficient for the transferred energy, scalar defect,
and gradient estimates. -/
def selectedPoissonConstant (n : ℕ) (CE CR CG : ℝ) : ℝ :=
  (Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n) * (CE + 4 * CR) + Real.sqrt (2 * CG) + 1

/-- Nonnegative input energy coefficients give a positive output coefficient. -/
theorem selectedPoissonConstant_pos (n : ℕ) {CE CR CG : ℝ} (hCE : 0 ≤ CE) (hCR : 0 ≤ CR) :
    0 < selectedPoissonConstant n CE CR CG := by
  unfold selectedPoissonConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Transfer one actual selected-time potential to all five frozen outputs
on the source ball. The preliminary potential-distance comparison remains an
explicit hypothesis, and the error budget is not yet identified with entropy. -/
theorem isSharpPoissonRegularization_of_selected_time
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ r s ε η CE CR CG : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hε : 0 ≤ ε)
    (hη : 0 ≤ η) (hCE : 0 ≤ CE) (hCR : 0 ≤ CR) (hCG : 0 ≤ CG)
    (hs : s ∈ Icc (r ^ 2) (2 * r ^ 2)) (hscale : δ * (2 * Real.sqrt s) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x : M) {f h : M → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g x (4 * Real.sqrt s)))
    (hΔ : ∀ y ∈ riemannianBallOf g x (4 * Real.sqrt s),
      laplacian (LeviCivita g) g h y = 2 * (Module.finrank ℝ E : ℝ))
    (hE : (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤ CE * η)
    (hQ : (∫ y, squaredDistanceDefect g h y ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (2 * Real.sqrt s)]) ≤ CR * s ^ 2 * η)
    (hG : ∀ y ∈ riemannianBallOf g x (2 * Real.sqrt s), normGradSqFun g h y ≤ CG * s)
    (hcorr : ∀ y ∈ riemannianBallOf g x (2 * Real.sqrt s), |h y - f y| ≤ (ε / 4) * s)
    (hmodel : ∀ y ∈ riemannianBallOf g x (2 * r),
      |f y - (riemannianEDistOf g x y).toReal ^ 2| ≤ (ε / 2) * r ^ 2) :
    IsSharpPoissonRegularization g (Module.finrank ℝ E) δ ε
      (selectedPoissonConstant (Module.finrank ℝ E) CE CR CG) r x (ENNReal.ofReal η) h := by
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let D := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n
  let C := selectedPoissonConstant n CE CR CG
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 ≤ C := (selectedPoissonConstant_pos n hCE hCR).le
  have hCE' : D * CE ≤ C := by
    dsimp only [C, selectedPoissonConstant]
    have := mul_nonneg hD hCR
    nlinarith only [this, Real.sqrt_nonneg (2 * CG)]
  have hCR' : 4 * D * CR ≤ C := by
    dsimp only [C, selectedPoissonConstant]
    have := mul_nonneg hD hCE
    nlinarith only [this, Real.sqrt_nonneg (2 * CG)]
  have hCG' : Real.sqrt (2 * CG) ≤ C := by
    have := mul_nonneg hD (show 0 ≤ CE + 4 * CR by positivity)
    dsimp only [C, selectedPoissonConstant]
    linarith only [this]
  have hs0 : 0 < s := (sq_pos_of_pos hr).trans_le hs.1
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hsr : r ≤ Real.sqrt s := by
    nlinarith only [hs.1, Real.sq_sqrt hs0.le, hsqrt, hr]
  have hsub : riemannianBallOf g x (2 * r) ⊆ riemannianBallOf g x (2 * Real.sqrt s) :=
    riemannianBallOf_mono g x (by linarith)
  have hsub4 : riemannianBallOf g x (2 * r) ⊆ riemannianBallOf g x (4 * Real.sqrt s) :=
    riemannianBallOf_mono g x (by linarith)
  let U := riemannianBallOf g x (4 * Real.sqrt s)
  let K := {y : M | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * Real.sqrt s)}
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact x (2 * Real.sqrt s)
  have hKU : K ⊆ U := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < 4 * Real.sqrt s)).mpr (by linarith))
  have hBK : riemannianBallOf g x (2 * Real.sqrt s) ⊆ K := by
    intro y hy
    exact (show riemannianEDistOf g x y < ENNReal.ofReal (2 * Real.sqrt s) from hy).le
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hEi : IntegrableOn (sharpPoissonEnergy g n δ h)
      (riemannianBallOf g x (2 * Real.sqrt s)) μ :=
    integrableOn_correctedHessianEnergy g 2 (((n : ℝ) - 1) * δ ^ 2) hU hh hK hKU hBK
  have hQi : IntegrableOn (fun y => squaredDistanceDefect g h y ^ 2)
      (riemannianBallOf g x (2 * Real.sqrt s)) μ :=
    integrableOn_squaredDistanceDefect_sq g hU hh hK hKU hBK
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg x (by positivity : 0 < 2 * r)
  have hEin : Integrable (sharpPoissonEnergy g n δ h) μ[|riemannianBallOf g x (2 * r)] := by
    unfold ProbabilityTheory.cond
    exact (hEi.mono_set hsub).smul_measure (by simpa using hmass.1)
  have hQin : Integrable (fun y => squaredDistanceDefect g h y ^ 2)
      μ[|riemannianBallOf g x (2 * r)] := by
    unfold ProbabilityTheory.cond
    exact (hQi.mono_set hsub).smul_measure (by simpa using hmass.1)
  have hEnonneg := sharpPoissonEnergy_nonneg g
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _) : 1 ≤ n) δ hRic h
  have hEout : (∫ y, sharpPoissonEnergy g n δ h y ∂μ[|riemannianBallOf g x (2 * r)]) ≤ C * η := by
    have hb := real_ball_average_le_of_dyadic_heat_time g hg hδ hr hs hscale hRic x hEnonneg hEi
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hE hD)
    exact hb'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCE' hη])
  have hQout : (∫ y, squaredDistanceDefect g h y ^ 2 ∂μ[|riemannianBallOf g x (2 * r)]) ≤
      (C * r ^ 4) * η := by
    have hb := real_ball_average_le_of_dyadic_heat_time g hg hδ hr hs hscale hRic x
      (fun y => sq_nonneg (squaredDistanceDefect g h y)) hQi
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hQ hD)
    have hs2 : s ^ 2 ≤ 4 * r ^ 4 := by
      nlinarith only [mul_self_le_mul_self hs0.le hs.2]
    have hcoef := mul_le_mul_of_nonneg_right hCR' (mul_nonneg (pow_nonneg hr.le 4) hη)
    have htime := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ D * CR * η by positivity)
    nlinarith only [hb', hcoef, htime]
  refine ⟨hr, hmass.1, hmass.2, hh.mono hsub4,
    (fun y hy => hΔ y (hsub4 hy)), ?_, ?_, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hEin (Eventually.of_forall hEnonneg)]
    exact (ENNReal.ofReal_le_ofReal hEout).trans_eq (ENNReal.ofReal_mul (by positivity))
  · change (∫⁻ y, ENNReal.ofReal (squaredDistanceDefect g h y ^ 2)
      ∂μ[|riemannianBallOf g x (2 * r)]) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hQin (Eventually.of_forall (fun y => sq_nonneg _))]
    exact (ENNReal.ofReal_le_ofReal hQout).trans_eq (ENNReal.ofReal_mul (by positivity))
  · intro y hy
    have hb := (hG y (hsub hy)).trans (mul_le_mul_of_nonneg_left hs.2 hCG)
    have hsquare := Real.sq_sqrt (show 0 ≤ 2 * CG by positivity)
    have htarget : Real.sqrt (normGradSqFun g h y) ≤ Real.sqrt (2 * CG) * r := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      nlinarith only [hb, hsquare]
    exact htarget.trans (mul_le_mul_of_nonneg_right hCG' hr.le)
  · intro y hy
    have hb := abs_sub_le (h y) (f y) ((riemannianEDistOf g x y).toReal ^ 2)
    have ht := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ ε / 4 by positivity)
    nlinarith only [hb, hcorr y (hsub hy), hmodel y hy, ht]

end CheegerJiangNaber
