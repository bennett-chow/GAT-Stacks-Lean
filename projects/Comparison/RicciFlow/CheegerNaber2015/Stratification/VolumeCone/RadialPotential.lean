/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ReplacementEnergy
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonPoincare

/-! Native smooth squared-distance potentials with simultaneous scalar and gradient error bounds. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Analysis Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradFun_shift (g : SmoothRiemannianMetric I M) (f : M → ℝ) (c : ℝ) (x : M) :
    gradFun g (fun y => c + f y) x = gradFun g f x := by
  by_cases h : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · change gradientFun g (fun y => c + f y) x = gradientFun g f x
    rw [gradientFun_add g mdifferentiableAt_const h, gradientFun_const, zero_add]
  · have h' : ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c + f y) x := by
      intro H
      have HH := H.sub (mdifferentiableAt_const (c := c))
      exact h (by simpa only [Pi.sub_def, add_sub_cancel_left] using HH)
    simp only [gradFun_def, mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth constant-Laplacian approximation to the original squared distance across its cut
locus. Both the height and the energy error are controlled by a single radial defect. -/
theorem exists_squared_distance_poisson_potential (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (o p : M) {R : ℝ} (hR : 0 < R) (hs : R ≤ 1 / 4)
    (hfar : 6 * R ≤ (riemannianEDistOf g o p).toReal) :
    let n := Module.finrank ℝ E
    let S := 2 * R
    let c := 2 * (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) * S
    let K := 4 + 2 * c * (1 + 16 / annularCutoffForcing n)
    let C := 2 + 16 / annularCutoffForcing n
    let U := riemannianBallOf g o R
    let μ := riemannianVolumeMeasure I M g
    let χ := quadraticBallCutoff g o S
    let d₂ := fun x => (riemannianEDistOf g o x).toReal ^ 2
    ∀ z ∈ scalarH10 g (riemannianBallOf g o S), (tensorH1ScalarLpNoncompact g z : M → ℝ) =ᵐ[μ] χ →
      let e := K * (c * (∫ x, χ x ∂μ) - ‖tensorCovGradL2Compl g 0 0 z‖ ^ 2)
      ∃ b : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U ∧
        (∀ x ∈ U, laplacian (LeviCivita g) g b x = c ∧ |b x| ≤ (4 + K) * R ^ 2) ∧
        IntegrableOn (fun x => (b x - d₂ x) ^ 2) U μ ∧
        (∫ x in U, (b x - d₂ x) ^ 2 ∂μ) ≤ C * R ^ 2 * e ∧
        IntegrableOn (fun x => g.inner x (gradFun g b x - gradFun g d₂ x)
          (gradFun g b x - gradFun g d₂ x)) U μ ∧
        (∫ x in U, g.inner x (gradFun g b x - gradFun g d₂ x)
          (gradFun g b x - gradFun g d₂ x) ∂μ) ≤ e := by
  intro n S c K C U μ χ d₂ z hz hre e
  obtain ⟨w, h, hw, hr, hsm, hΔ, hE⟩ :=
    exists_radial_poisson_replacement g hg hn hRic o p hR hs hfar z hz hre
  let b := fun x => S ^ 2 + h x
  let J := tensorH1ScalarLpNoncompact g
  let f := fun x => d₂ x - S ^ 2
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  obtain ⟨herr, hgi, hge⟩ := radial_replacement_actual_errors g hg o hR
    (show R < S by dsimp [S]; linarith) z w h hw hre hr hsm
  change (J w : M → ℝ) =ᵐ[μ.restrict U] (fun x => h x - f x) at herr
  have hval : (J w : M → ℝ) =ᵐ[μ.restrict U] (fun x => b x - d₂ x) := by
    exact herr.mono fun x hx => hx.trans (by dsimp [f, b]; ring)
  have heq : (fun x => J w x ^ 2) =ᵐ[μ.restrict U] (fun x => (b x - d₂ x) ^ 2) :=
    hval.mono fun x hx => congrArg (fun a : ℝ => a ^ 2) hx
  have hI : Integrable (fun x => J w x ^ 2) μ := (Lp.memLp _).integrable_sq
  have hpr := small_ball_H10_quadratic_poincare g hg hn o p hR hfar
    (small_ball_poisson_ricci_of_global g hRic o hR hs) w hw
  have hgrad (x : M) : gradFun g f x = gradFun g d₂ x := by
    rw [show f = fun y => -(S ^ 2) + d₂ y by funext y; dsimp [f]; ring]
    exact gradFun_shift _ _ _ _
  have hgb (x : M) : gradFun g b x = gradFun g h x := gradFun_shift _ _ _ _
  change IntegrableOn (fun x => g.inner x (gradFun g h x - gradFun g f x)
    (gradFun g h x - gradFun g f x)) U μ at hgi
  change (∫ x in U, g.inner x (gradFun g h x - gradFun g f x)
    (gradFun g h x - gradFun g f x) ∂μ) = _ at hge
  refine ⟨b, contMDiffOn_const.add hsm, ?_, hI.integrableOn.congr heq, ?_, ?_, ?_⟩
  · intro x hx
    have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hsm.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    refine ⟨(laplacian_add_const _ _ _ hnear
      ((gradientFun_contMDiffAt g (hsm.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt
        (by simp))).trans (hΔ x hx).1, ?_⟩
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg S)]
      have H := (hΔ x hx).2
      change |h x| ≤ K * R ^ 2 at H
      dsimp only [S]
      linarith only [H, show (2 * R) ^ 2 + K * R ^ 2 = (4 + K) * R ^ 2 by ring])
  · rw [← integral_congr_ae heq]
    apply (setIntegral_le_integral hI (Eventually.of_forall fun x => sq_nonneg _)).trans
    have hsquare : (∫ x, J w x ^ 2 ∂μ) = ‖J w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply', conj_trivial, pow_two]
      rfl
    rw [hsquare]
    exact hpr.trans (mul_le_mul_of_nonneg_left hE (by
      positivity [(annular_cutoff_forcing_gap_properties n).1]))
  · simpa only [hgb, hgrad] using hgi
  · simpa only [hgb, hgrad] using hge.le.trans hE

end DifferentialGeometry
