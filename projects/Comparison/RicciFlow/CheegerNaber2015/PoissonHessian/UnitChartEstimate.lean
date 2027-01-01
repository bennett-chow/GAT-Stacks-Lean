/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.IntrinsicChartMoment
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartInterior

/-! # Local elliptic estimate for Poisson data on a genuine harmonic-radius chart -/

noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Curvature
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.L2 Integral.Measure
  Tensor0SBundle
universe u
variable {n : ℕ}
local notation "Xn" => Coordinates n

/-- The normalized local estimate underlying (7.28). It uses only the value, forcing, and
first-derivative control available on the original open balls. -/
theorem exists_unit_chart_poisson_estimate (hn : 2 ≤ n) {m L q : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hq : 1 ≤ q) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ 0 ≤ C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) {o : M}
      {φ : OpenPartialHomeomorph Xn M}, IsEllipticChart g m L o 1 φ →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) → ∀ f : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g o 2) →
      (∀ x ∈ riemannianBallOf g o 2, |f x| ≤ 1) →
      (∀ x ∈ riemannianBallOf g o 1, |laplacian (LeviCivita g) g f x| ≤ 1) →
      (∀ x ∈ riemannianBallOf g o 1, Real.sqrt (normGradSqFun g f x) ≤ 1) →
      (∀ x ∈ riemannianBallOf g o 1, ∀ y ∈ riemannianBallOf g o 1,
        |f x - f y| ≤ (riemannianEDistOf g x y).toReal) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      let B := riemannianBallOf g o κ
      (∫⁻ y in B, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q) ∂μ) ≤
        ENNReal.ofReal C * μ B := by
  let R := chartAnchor m
  have hR : 0 < R := chartAnchor_pos hm
  obtain ⟨r,C,hr,hr1,_,hC,H⟩ := exists_unit_chart_intrinsic_moment.{u} hn m hL hR
    (min_le_left ..) zero_le_one hq
  let κ := chartInteriorRadius m r
  have hκ : 0 < κ := chartInteriorRadius_pos hm hr
  have hκr : κ ≤ r := mul_le_of_le_one_left hr.le (min_le_right ..)
  let D := (2*(1+L)/(min m 1*m))^n
  have hD : 0 ≤ D := pow_nonneg (div_nonneg (by positivity) (mul_nonneg (le_min hm.le zero_le_one)
    hm.le)) _
  refine ⟨κ,C*D,hκ,by linarith,mul_nonneg hC hD,?_⟩
  intro M _ _ _ _ _ _ _ g hg o φ he hRic f hf hb hΔ hgrad hlip
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ Xn) := ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  let K := riemannianClosedBallOf g o 1
  let U := riemannianBallOf g o 2
  let B := riemannianBallOf g o κ
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hKU : K ⊆ U := fun z hz => (show riemannianEDistOf g o z ≤ ENNReal.ofReal 1 from hz).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<2)).mpr (by norm_num))
  have hK₁ : riemannianBallOf g o 1 ⊆ K := fun z hz =>
    (show riemannianEDistOf g o z < ENNReal.ofReal 1 from hz).le
  obtain ⟨F,hFb,hFe⟩ := exists_bounded_compact_smooth_datum hK hU hKU hf zero_le_one hb
  have hcontrol : LocalPoissonControl g o F.val R 1 := by
    refine ⟨hFb,fun z hz => ?_,fun z hz => ?_,fun x hx y hy => ?_,
      fun x _ => exterior_of_elliptic_chart he (by omega) x⟩
    · rw [laplacian_congr_of_eventuallyEq _ _ F.val.contMDiff.contMDiffAt
        (hf.contMDiffAt (hU.mem_nhds (hKU (hK₁ hz)))) (hFe z (hK₁ hz))]
      exact hΔ z hz
    · have he' : gradFun g F.val z = gradFun g f z := by
        rw [gradFun_def,gradFun_def,(hFe z (hK₁ hz)).mfderiv_eq,
          (hFe z (hK₁ hz)).self_of_nhds]
        rfl
      change Real.sqrt (g.inner z (gradFun g F.val z) (gradFun g F.val z)) ≤ 1
      rw [he']
      exact hgrad z hz
    · rw [(hFe x (hK₁ hx)).self_of_nhds,(hFe y (hK₁ hy)).self_of_nhds,one_mul]
      exact hlip x hx y hy
  have hraw := H g hg he hRic F hcontrol
  have him := inner_ball_subset_chart_image he hr (by linarith)
  have hvol := coordinate_volume_le_inner_ball he hr (by linarith)
  change (∫⁻ y in B, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q) ∂μ) ≤ _
  have h₁ : B ⊆ riemannianBallOf g o 1 := riemannianBallOf_mono g o (by linarith)
  apply le_trans (le_of_eq (setLIntegral_congr_fun (μ := μ) (s := B)
    ((isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet :
      MeasurableSet B) (f := fun y => ENNReal.ofReal
      (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q))
    (g := fun y => ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g F.val y)) ^ q))
    (fun z hz => by
      have heq : hessTensorAt g f z = hessTensorAt g F.val z := by
        ext a
        have hv : a = vec2 (I := 𝓡 n) (a 0) (a 1) := by funext k; fin_cases k <;> rfl
        rw [hv,hessTensorAt_apply,hessTensorAt_apply,hessFun_congr g (hFe z (hK₁ (h₁ hz))).symm]
      dsimp only
      rw [heq])))
  exact (lintegral_mono_set him).trans (hraw.trans ((mul_le_mul' le_rfl hvol).trans_eq
    (by rw [ENNReal.ofReal_mul hC,mul_assoc])))

end DifferentialGeometry.PoissonHessian
