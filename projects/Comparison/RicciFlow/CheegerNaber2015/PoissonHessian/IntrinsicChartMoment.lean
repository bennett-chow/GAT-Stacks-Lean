/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.LocalMoments
import RicciFlow.CheegerNaber2015.PoissonHessian.FiniteMoments

/-! # Hilbert–Schmidt Hessian moments in the image of an elliptic harmonic chart -/

noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Operator Geometry.Curvature
  Geometry.Connection Tensor0SBundle Integral.Measure Integral.L2 HarmonicRadius
variable {n : ℕ}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n
universe u

/-- The Euclidean component estimates control the full intrinsic Hessian integrated against
actual Riemannian volume on the chart image. -/
theorem exists_unit_chart_intrinsic_moment (hn : 2 ≤ n) (m : ℝ) {L R G q : ℝ}
    (hL : 0 ≤ L) (hR : 0 < R) (hR' : R ≤ 1 / 8) (hG : 0 ≤ G) (hq : 1 ≤ q) :
    ∃ r C : ℝ, 0 < r ∧ 6*r ≤ 1/2 ∧ L*(6*r) ≤ 1/4 ∧ 0 ≤ C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) {o : M}
      {φ : OpenPartialHomeomorph Xn M}, IsEllipticChart g m L o 1 φ →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ F : compactlySupportedSmoothFunctions (𝓡 n) M, LocalPoissonControl g o F.val R G →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      (∫⁻ y in φ '' ball 0 r, ENNReal.ofReal (Real.sqrt (normSq0S g y 2
        (hessTensorAt g F.val y)) ^ q) ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
        ENNReal.ofReal C * volume (ball (0 : Xn) r) := by
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨r,C,hr,hr₁,hLr,hC,H⟩ := exists_unit_chart_coordinate_moments.{u} hn m hL hR hR' hG hq₀
  let P := (n : ℝ)^2 * coordinateInverseBound n m
  let J := chartHessianDrift n m 1 * coordinateSlope n L G
  let B := finiteMomentBound (Fintype.card (Ib × Ib)) P J C q
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) (coordinateInverseBound_nonneg n m)
  have hJ : 0 ≤ J := mul_nonneg (chartHessianDrift_nonneg n m zero_lt_one)
    (coordinateSlope_nonneg n hL hG)
  have hB : 0 ≤ B := by
    dsimp only [B,finiteMomentBound]
    positivity
  have hLpow := pow_nonneg hL n
  refine ⟨r,L^n * B,hr,hr₁,hLr,mul_nonneg hLpow hB,?_⟩
  intro M _ _ _ _ _ _ _ g hg o φ he hRic F hF
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let S := ball (0 : Xn) r
  let Fg (x : M) := Real.sqrt (normSq0S g x 2 (hessTensorAt g F.val x))
  let e (p : Ib × Ib) := secondEntry (F.val ∘ φ) p.1 p.2
  have hFgc : Continuous Fg := Real.continuous_sqrt.comp (continuous_iff_continuousAt.mpr
    (fun x => continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      F.val.contMDiff.contMDiffOn (mem_univ x)))
  have hQ : Continuous (fun x => Fg x ^ q) := (Real.continuous_rpow_const hq₀.le).comp hFgc
  have hsub : S ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have he' (p : Ib × Ib) : AEMeasurable (e p) (volume.restrict S) :=
    (((continuousOn_secondEntry isOpen_ball
      (he.chart.contDiffOn_scalar_comp F.val.contMDiff.contMDiffOn) p.1 p.2).mono hsub).aemeasurable
      isOpen_ball.measurableSet)
  have hraw := lintegral_rpow_of_finite_sum volume S (Fg ∘ φ) e hP hJ hC hq
    (.of_forall fun _ => Real.sqrt_nonneg _) he' (by
      filter_upwards [ae_restrict_mem (μ := volume) (isOpen_ball.measurableSet : MeasurableSet S)]
        with z hz
      let z' : coordinateBall n 1 := ⟨z,hsub hz⟩
      have hz' : φ z ∈ riemannianBallOf g o 1 :=
        riemannianBallOf_mono g o (by norm_num : (1/2:ℝ) ≤ 1) (inner_chart_image_mem he
          ((mem_ball_zero_iff.mp hz).trans (by linarith : r < 6*r)) (by linarith) hLr)
      have hh := intrinsic_hessian_le_coordinate_sum he F.val.contMDiff.contMDiffOn z'
      apply hh.trans (mul_le_mul_of_nonneg_left _ hP)
      rw [Fintype.sum_prod_type]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (norm_fderiv_comp_le he F.val.contMDiff.contMDiffOn z' (hF.gradient _ hz'))
        (chartHessianDrift_nonneg n m zero_lt_one))) (fun p => H g hg he hRic F hF p.1 p.2)
  have himg := (chart_lintegral_bounds he.ellipticity isOpen_ball isOpen_ball.measurableSet hsub
    (he.chart.smooth.of_le (by simp)) (φ.injOn.mono (hsub.trans he.chart.source_subset))
    (fun x => ENNReal.ofReal (Fg x ^ q)) hQ.measurable.ennreal_ofReal.aemeasurable).2
  exact himg.trans ((mul_le_mul' le_rfl hraw).trans_eq (by
    rw [ENNReal.ofReal_mul hLpow,mul_assoc]))

end DifferentialGeometry.PoissonHessian
