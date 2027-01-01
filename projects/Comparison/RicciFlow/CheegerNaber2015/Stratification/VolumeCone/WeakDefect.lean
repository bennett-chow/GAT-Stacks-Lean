/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TentIntegral
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Sobolev.DistributionH1Energy

/-! A positive radial Laplacian defect acting on genuine zero-boundary Sobolev tests. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral Tensor0SBundle
  Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the ball, the linear functional c∫v−⟨∇χ,∇v⟩ is nonnegative on every nonnegative
H¹₀ test. Here χ=R²−d² and c is the sharp dimensional comparison bound. -/
theorem quadraticBallCutoff_weak_energy_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g o R
    let χ := quadraticBallCutoff g o R
    let c := 2 * (Module.finrank ℝ E : ℝ) + 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R
    ∀ z : TensorH1Compl g 0 0, (tensorH1ScalarLpNoncompact g z : M → ℝ) =ᵐ[μ] χ →
      ∀ P : Lp ℝ 2 μ, (∀ᵐ x ∂μ, x ∈ U → P x = 1) →
      ∀ w ∈ scalarH10 g U, (∀ᵐ x ∂μ, 0 ≤ tensorH1ScalarLpNoncompact g w x) →
        ⟪tensorCovGradL2Compl g 0 0 z, tensorCovGradL2Compl g 0 0 w⟫_ℝ ≤
          c * ⟪P, tensorH1ScalarLpNoncompact g w⟫_ℝ := by
  intro μ U χ c z hz P hP w hw hpos
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  let l := (innerSL ℝ (D z)).comp D - c • (innerSL ℝ P).comp J
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hconst : IsLaplacianLEDistributionalOn g (fun _ => -(R ^ 2)) (fun _ => 0) U := by
    apply IsLaplacianLEDistributionalOn.of_smooth g hU contMDiff_const
      (continuous_const.continuousOn.locallyIntegrableOn hU.measurableSet)
    intro x _
    exact (Δ_g_const g (-(R ^ 2)) x).le
  have hD := ((isLaplacianLEDistributionalOn_cappedSquaredDistance g hg o hq hR.le hRic).mono
    hU (subset_univ _)).add hconst
  have hre : ∀ᵐ x ∂μ, x ∈ U → J (-z) x =
      cappedSquaredDistance g o R x + -(R ^ 2) := by
    dsimp only [J]
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (tensorH1ScalarLpNoncompact g z), hz] with x hx hxz _
    rw [hx]
    change -(tensorH1ScalarLpNoncompact g z x) = _
    rw [hxz]
    dsimp only [χ, quadraticBallCutoff]
    ring
  have htest (T : SmoothCcTensorH1 g 0 0)
      (hs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U)
      (h0 : ∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) :
      l (smoothToTensorH1Compl g 0 0 T) ≤ 0 := by
    let S := smoothToTensorH1Compl g 0 0 T
    let f := TensorRSField.scalar0 T.toCcTensor.toSection
    have hE := tensorH1_energy_ge_of_local_distributional_laplacian g hD (-z) hre T hs h0
    have hJ : (J S : M → ℝ) =ᵐ[μ] f := by
      dsimp only [J, S]
      rw [tensorH1ScalarLpNoncompact_smooth]
      exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
    have hpair : ⟪P, J S⟫_ℝ = ∫ x, f x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ, hP] with x hx hpx
      change J S x * P x = _
      rw [hx]
      by_cases hxs : x ∈ tsupport f
      · rw [hpx (hs hxs), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul]
    change -(∫ x, (c + 0) * f x ∂μ) ≤ ⟪D (-z), D S⟫_ℝ at hE
    rw [add_zero, integral_const_mul, map_neg, inner_neg_left] at hE
    change ⟪D z, D S⟫_ℝ - c * ⟪P, J S⟫_ℝ ≤ 0
    rw [hpair]
    linarith only [hE]
  have HH := scalarH10_linear_le_of_nonnegative_smooth_tests g U l htest ⟨w, hw⟩ hpos
  exact sub_nonpos.mp HH

end DifferentialGeometry
