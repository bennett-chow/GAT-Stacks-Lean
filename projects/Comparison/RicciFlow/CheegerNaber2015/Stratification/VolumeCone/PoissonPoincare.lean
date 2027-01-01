/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.CompactProductEnergy
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonDatum
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BallH10Coercivity

/-! A bounded Poisson barrier gives a quantitative scale-sensitive Dirichlet Poincaré estimate. -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem Integral.L2
  Analysis.Parabolic.TensorSpectral Tensor0SBundle Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The positive supersolution T−P controls compactly supported tests in a domain where
ΔP=1. Writing f=k(T−P) leaves the nonnegative remainder (T−P)²|∇k|². -/
theorem poisson_barrier_poincare_test (g : SmoothRiemannianMetric I M)
    {U : Set M} (P : compactlySupportedSmoothFunctions I M) {T : ℝ} (hT : 0 ≤ T)
    (hP : ∀ x, 0 ≤ P.val x ∧ P.val x < T)
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g P.val x = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfu : Function.support f ⊆ U) :
    (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      T * ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let V := fun x => T - P.val x
  let k := fun x => f x / V x
  let φ := fun x => V x * (k x * k x)
  have hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ V := contMDiff_const.sub P.val.contMDiff
  have hVp (x : M) : 0 < V x := sub_pos.mpr (hP x).2
  have hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k := hf.div₀ hV (fun x => (hVp x).ne')
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := hV.mul (hk.mul hk)
  have hkf : (fun x => V x * k x) = f := by
    funext x
    exact mul_div_cancel₀ (f x) (hVp x).ne'
  have hkc : HasCompactSupport k := by
    apply hfc.mono'
    intro x hx
    apply subset_tsupport
    by_contra hh
    exact hx (by simp only [k, Function.notMem_support.mp hh, zero_div])
  have hφc : HasCompactSupport φ := hkc.mul_right.mul_left
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfint : Integrable (fun x => f x ^ 2) μ :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using (hfc.mul_right : HasCompactSupport (fun x => f x * f x)))
  have hφint : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hfirst : (∫ x, f x ^ 2 ∂μ) ≤ T * ∫ x, φ x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hfint (hφint.const_mul T)
    intro x
    have hh := mul_nonneg (hP x).1 (mul_nonneg (hVp x).le (sq_nonneg (k x)))
    have hvk := congrFun hkf x
    change V x * k x = f x at hvk
    change f x ^ 2 ≤ T * (V x * (k x * k x))
    rw [← hvk]
    have hv : P.val x = T - V x := by dsimp [V]; ring
    rw [hv] at hh
    nlinarith only [hh]
  have hprod := integral_normGradSq_mul_eq g hV hk hkc
  have hkV : (fun x => k x * V x) = f := by simpa only [mul_comm] using hkf
  rw [hkV] at hprod
  have heq : (fun x => k x ^ 2 * V x * ΔG g ⟨V, hV⟩ x) = fun x => -φ x := by
    funext x
    by_cases hx : x ∈ U
    · have hΔV : ΔG g ⟨V, hV⟩ x = -1 := by
        rw [← laplacian_levi_eq g hV x]
        change laplacian (LeviCivita g) g (fun y => T - P.val y) x = -1
        rw [laplacian_sub_at_of_contMDiffAt _ _ contMDiffAt_const P.val.contMDiff.contMDiffAt,
          laplacian_const, hΔ x hx, zero_sub]
      rw [hΔV]
      dsimp only [φ]
      ring
    · have hz : f x = 0 := by by_contra hh; exact hx (hfu hh)
      simp only [φ, k, hz, zero_div, zero_mul, mul_zero, neg_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [heq, integral_neg, neg_neg] at hprod
  apply hfirst.trans (mul_le_mul_of_nonneg_left _ hT)
  rw [hprod]
  exact le_add_of_nonneg_right (integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg _ _ _))

/-- The same barrier controls the scalar L² norm of every element of the genuine H¹₀
completion, with no regularity assumption on the boundary of U. -/
theorem poisson_barrier_poincare_H10 (g : SmoothRiemannianMetric I M)
    {U : Set M} (P : compactlySupportedSmoothFunctions I M) {T : ℝ} (hT : 0 ≤ T)
    (hP : ∀ x, 0 ≤ P.val x ∧ P.val x < T)
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g P.val x = 1) :
    ∀ w ∈ scalarH10 g U, ‖tensorH1ScalarLpNoncompact g w‖ ^ 2 ≤
      T * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 := by
  have hc : IsClosed {w : TensorH1Compl g 0 0 | ‖tensorH1ScalarLpNoncompact g w‖ ^ 2 ≤
      T * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2} :=
    isClosed_le ((tensorH1ScalarLpNoncompact g).continuous.norm.pow 2)
      (continuous_const.mul ((tensorCovGradL2Compl g 0 0).continuous.norm.pow 2))
  apply closure_minimal ?_ hc
  rintro _ ⟨S, hS, rfl⟩
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have H := poisson_barrier_poincare_test g P hT hP hΔ
    (TensorRSField.scalar0_smooth S.toCcTensor.toSection)
    (SmoothCcTensor.hasCompactSupport_scalar0 g S.toCcTensor) ((subset_tsupport f).trans hS)
  change ‖tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S)‖ ^ 2 ≤
    T * ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)‖ ^ 2
  rw [tensorH1ScalarLpNoncompact_smooth, Lp.norm_toLp, ← SmoothCcTensor.norm_eq_scalar0_eLpNorm,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe,
    scalar_covGrad_norm_sq_energy_noncompact, ← real_inner_self_eq_norm_sq,
    SmoothCcTensor.inner_eq_integral_scalar0_mul]
  simpa only [pow_two, normGradSqFun_def] using H

/-- For every small Ricci comparison ball with an exterior anchor, the H¹₀ Poincaré
constant is bounded by a dimensional multiple of the radius squared. -/
theorem small_ball_H10_quadratic_poincare [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o p : M) {R : ℝ}
    (hR : 0 < R) (hfar : 6 * R ≤ (riemannianEDistOf g o p).toReal)
    (hRic : VolumeComparison.ricciBoundedBelowOn g (riemannianBallOf g o (30 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (16 * R ^ 2))) :
    ∀ w ∈ scalarH10 g (riemannianBallOf g o R), ‖tensorH1ScalarLpNoncompact g w‖ ^ 2 ≤
      (2 + 16 / Analysis.annularCutoffForcing (Module.finrank ℝ E)) * R ^ 2 *
        ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 := by
  obtain ⟨P, hb, hΔ⟩ := exists_compact_poisson_datum_on_ball g hg hn o p hR zero_le_one hfar hRic
  apply poisson_barrier_poincare_H10 g P (by
    positivity [(Analysis.annular_cutoff_forcing_gap_properties (Module.finrank ℝ E)).1]) _ hΔ
  intro x
  refine ⟨(hb x).1, ?_⟩
  exact (hb x).2.trans_lt (by
    rw [one_mul]
    nlinarith only [sq_pos_of_pos hR])

end DifferentialGeometry
