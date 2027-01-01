/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Analysis.Integration.LocalGreenCompactTest
import CheegerColdingNaber.Analysis.Sobolev.NoncompactWeakChartPairing
import CheegerColdingNaber.Geometry.Measure.BallProbabilityIntegrable
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Normalized local Green identity for actual supported weak gradients. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Integral.DivergenceTheorem
open Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- An actual weak gradient with finite energy and scalar/gradient support
inside a ball satisfies local Green against functions smooth on a larger ball.
The source scalar need not be smooth or Lipschitz. -/
theorem integral_ballProbability_weak_gradient_eq_neg_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {u v : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * R)))
    (hG : HasWeakRiemannianGradLp g v G)
    (hGmem : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hzero : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ riemannianBallOf g o R → v x = 0 ∧ G x = 0) :
    Integrable (fun x : riemannianClosedBallOf g o R =>
      g.inner x (G x) (gradFun g u x)) (riemannianBallProbability g hg o R hR : Measure _) ∧
    (∫ x : riemannianClosedBallOf g o R, g.inner x (G x) (gradFun g u x)
      ∂(riemannianBallProbability g hg o R hR : Measure _)) =
      -∫ x : riemannianClosedBallOf g o R, v x * laplacian (LeviCivita g) g u x
        ∂(riemannianBallProbability g hg o R hR : Measure _) := by
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o R
  have hK : IsCompact K := hg.closedEBall_isCompact o R
  have hU : IsOpen (riemannianBallOf g o (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : K ⊆ riemannianBallOf g o (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  obtain ⟨F, hF, hFeq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hu
  obtain ⟨χ, hχ, hχc, hχone⟩ := Analysis.exists_bump_nhds (I := I) hK
  let w : M → ℝ := fun x => χ x * F x
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := hχ.mul hF
  have hwc : HasCompactSupport w := hχc.mul_right
  have hweq (x : M) (hx : x ∈ K) : w =ᶠ[𝓝 x] u := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx), hFeq x hx] with y hy hz
    change χ y * F y = u y
    rw [show χ y = 1 from hy, hz, one_mul]
  have hgrad (x : M) (hx : x ∈ K) : gradFun g w x = gradFun g u x := by
    simp only [gradFun_def, (hweq x hx).mfderiv_eq]
    rfl
  have hlap (x : M) (hx : x ∈ K) : laplacian (LeviCivita g) g w x =
      laplacian (LeviCivita g) g u x :=
    laplacian_congr_of_eventuallyEq (LeviCivita g) g hw.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds (hKU hx))) (hweq x hx)
  let X := gradG g ⟨w, hw⟩
  have hX : HasCompactSupport X := hasCompactSupport_grad_g g _ hwc
  have hp : (fun x => g.inner x (G x) (X x)) =ᵐ[μ]
      (fun x => g.inner x (G x) (gradFun g u x)) := by
    filter_upwards [hzero] with x hx
    by_cases hxB : x ∈ riemannianBallOf g o R
    · change g.inner x (G x) (gradFun g w x) = _
      rw [hgrad x (show riemannianEDistOf g o x < ENNReal.ofReal R from hxB).le]
    · simp only [(hx hxB).2, map_zero, zero_apply]
  have hr : (fun x => v x * divergenceG g X x) =ᵐ[μ]
      (fun x => v x * laplacian (LeviCivita g) g u x) := by
    filter_upwards [hzero] with x hx
    by_cases hxB : x ∈ riemannianBallOf g o R
    · change v x * ΔG g ⟨w, hw⟩ x = _
      rw [← laplacian_levi_eq g hw,
        hlap x (show riemannianEDistOf g o x < ENNReal.ofReal R from hxB).le]
    · rw [(hx hxB).1, zero_mul, zero_mul]
  have hint := (hG.pairing_integrable_compact hGmem X hX).congr hp
  refine ⟨integrable_ballProbability_of_integrable g hg o hR hint, ?_⟩
  have hleft : (∫ x in riemannianBallOf g o R,
      g.inner x (G x) (gradFun g u x) ∂μ) = ∫ x, g.inner x (G x) (gradFun g u x) ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero] with x hx
    intro hxB
    rw [(hx hxB).2, map_zero, zero_apply]
  have hright : (∫ x in riemannianBallOf g o R,
      v x * laplacian (LeviCivita g) g u x ∂μ) =
      ∫ x, v x * laplacian (LeviCivita g) g u x ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero] with x hx
    intro hxB
    rw [(hx hxB).1, zero_mul]
  have hgreen : (∫ x, g.inner x (G x) (gradFun g u x) ∂μ) =
      -∫ x, v x * laplacian (LeviCivita g) g u x ∂μ := by
    rw [← integral_congr_ae hp, hG.pairing_eq X hX, integral_congr_ae hr]
  rw [integral_riemannianBallProbability g hg o R hR
      (fun x => g.inner x (G x) (gradFun g u x)),
    integral_riemannianBallProbability g hg o R hR
      (fun x => v x * laplacian (LeviCivita g) g u x)]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  rw [hleft, hright, hgreen, mul_neg]
end DifferentialGeometry
