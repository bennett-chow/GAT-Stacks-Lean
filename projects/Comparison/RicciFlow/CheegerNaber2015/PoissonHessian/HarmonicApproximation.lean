/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.SmallBallBarrier
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicComparison

/-! # Quadratic approximation of a bounded Poisson solution by genuine harmonic functions -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.PoissonHessian
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
  Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded smooth compact datum with bounded, variable Laplacian admits a harmonic
replacement with uniform quadratic error on its intrinsic ball. -/
theorem exists_harmonic_uniform_approximation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hfar : 6 * r ≤ (riemannianEDistOf g x y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g x (30 * r))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (f : compactlySupportedSmoothFunctions I M) (hbound : ∀ z, |f.val z| ≤ 1)
    (hΔ : ∀ z ∈ riemannianBallOf g x r, |laplacian (LeviCivita g) g f.val z| ≤ 1) :
    ∃ b : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ b (riemannianBallOf g x r) ∧
      (∀ z ∈ riemannianBallOf g x r, laplacian (LeviCivita g) g b z = 0) ∧
      (∀ z ∈ riemannianBallOf g x r, |b z| ≤ 1) ∧
      ∀ z ∈ riemannianBallOf g x r,
        |b z - f.val z| ≤ barrierFactor (Module.finrank ℝ E) * r ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let U := riemannianBallOf g x r
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  let z₀ := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g x (9 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1 ^ 2))) := by
    intro z hz v
    simpa only [one_pow,mul_neg_one] using
      hRic z (riemannianBallOf_mono g x (by linarith : 9 * r≤30 * r) hz) v
  obtain ⟨a,b,ht,hb,hba,hbh,hbb,ha,_,_,_⟩ := exists_bounded_smooth_ball_harmonic_replacement g hg
    hn x y hr zero_le_one (by linarith) hRic' f zero_le_one hbound
  obtain ⟨C,hC,hcoer⟩ := exists_ball_scalarH10_coercivity g hg hn x y hr zero_le_one
    (by linarith) hRic'
  obtain ⟨S,hS,hΔS⟩ := exists_nonnegative_small_ball_barrier g hg hn x y hr hr' hfar hRic
  have hrep : (J z₀ : M → ℝ) =ᵐ[μ] f.val := by
    change (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 _) : M → ℝ) =ᵐ[μ] _
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f) 2)
  have hpos (P : compactlySupportedSmoothFunctions I M)
      (hP : ∀ z ∈ U, laplacian (LeviCivita g) g P.val z ≤ 1) :
      ∀ z ∈ U, laplacian (LeviCivita g) g (P + S).val z ≤ 0 := by
    intro z hz
    rw [laplacian_levi_eq g (P + S).val.contMDiff z]
    change ΔG g (P.val + S.val) z ≤ 0
    rw [Δ_g_add]
    have hpz := hP z hz
    have hsz := hΔS z hz
    rw [laplacian_levi_eq g P.val.contMDiff z] at hpz
    rw [laplacian_levi_eq g S.val.contMDiff z] at hsz
    change ΔG g P.val z ≤ 1 at hpz
    change ΔG g S.val z = -1 at hsz
    linarith only [hpz,hsz]
  have hplus := harmonic_le_smooth_supersolution g hU hC.le hcoer f (f + S)
    (fun z _ => le_add_of_nonneg_right (hS z).1)
    (hpos f (fun z hz => (le_abs_self _).trans (hΔ z hz))) hrep hba hb.continuousOn ht ha
  have hrepm : (J (-z₀) : M → ℝ) =ᵐ[μ] (-f).val := by
    dsimp only [J]
    rw [map_neg]
    filter_upwards [hrep,Lp.coeFn_neg (J z₀)] with z hz hneg
    change (-(J z₀)) z = -f.val z
    rw [hneg]
    exact congrArg Neg.neg hz
  have hbm : (fun z => -b z) =ᵐ[μ] J (-a) := by
    dsimp only [J]
    rw [map_neg]
    filter_upwards [hba,Lp.coeFn_neg (J a)] with z hz hneg
    change -b z = (-(J a)) z
    rw [hneg]
    exact congrArg Neg.neg hz
  have htrace : -a - -z₀ ∈ scalarH10 g U := by
    rw [show -a - -z₀ = -(a - z₀) by abel]
    exact (scalarH10 g U).neg_mem ht
  have hneg : ∀ w ∈ scalarH10 g U, ⟪D (-a),D w⟫_ℝ = 0 := by
    intro w hw
    rw [map_neg,inner_neg_left,ha _ hw,neg_zero]
  have hfneg (z : M) (hz : z ∈ U) : laplacian (LeviCivita g) g (-f).val z ≤ 1 := by
    rw [laplacian_levi_eq g (-f).val.contMDiff z]
    change ΔG g ⟨fun w => -f.val w,f.val.contMDiff.neg⟩ z ≤ 1
    rw [Δ_g_neg g f.val.contMDiff,← laplacian_levi_eq g f.val.contMDiff z]
    linarith only [(abs_le.mp (hΔ z hz)).1]
  have hminus := harmonic_le_smooth_supersolution g hU hC.le hcoer (-f) (-f + S)
    (fun z _ => le_add_of_nonneg_right (hS z).1) (hpos (-f) hfneg)
    hrepm hbm hb.continuousOn.neg htrace hneg
  refine ⟨b,hb,hbh,hbb,fun z hz => ?_⟩
  have hupper : b z ≤ f.val z + S.val z := hplus z hz
  have hlower : -b z ≤ -f.val z + S.val z := hminus z hz
  exact abs_le.mpr ⟨by linarith [(hS z).2],by linarith [(hS z).2]⟩

end DifferentialGeometry.PoissonHessian
