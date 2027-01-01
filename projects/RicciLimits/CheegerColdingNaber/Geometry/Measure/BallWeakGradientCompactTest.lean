/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallWeakGradientGreen

/-! Normalized weak Green identity for tests supported inside the ball. -/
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


/-- An L2 source with an arbitrary finite-energy weak gradient satisfies normalized local Green
against a smooth test compactly supported inside the ball. No source scalar
or gradient vanishing on the ball boundary is required. -/
theorem integral_ballProbability_weak_gradient_compact_test_eq_neg_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {u v : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (huc : HasCompactSupport u)
    (huB : tsupport u ⊆ riemannianBallOf g o R)
    (hG : HasWeakRiemannianGradLp g v G)
    (hv : MemLp v 2 (riemannianVolumeMeasure I M g))
    (hGmem : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    :
    Integrable (fun x : riemannianClosedBallOf g o R =>
      g.inner x (G x) (gradFun g u x)) (riemannianBallProbability g hg o R hR : Measure _) ∧
    Integrable (fun x : riemannianClosedBallOf g o R =>
      v x * laplacian (LeviCivita g) g u x)
      (riemannianBallProbability g hg o R hR : Measure _) ∧
    (∫ x : riemannianClosedBallOf g o R, g.inner x (G x) (gradFun g u x)
      ∂(riemannianBallProbability g hg o R hR : Measure _)) =
      -∫ x : riemannianClosedBallOf g o R, v x * laplacian (LeviCivita g) g u x
        ∂(riemannianBallProbability g hg o R hR : Measure _) := by
  let μ := riemannianVolumeMeasure I M g
  let X := gradG g ⟨u, hu⟩
  have hX : HasCompactSupport X := hasCompactSupport_grad_g g _ huc
  have hgradzero (x : M) (hx : x ∉ riemannianBallOf g o R) : gradFun g u x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (huB h)))
  have hlapzero (x : M) (hx : x ∉ riemannianBallOf g o R) :
      laplacian (LeviCivita g) g u x = 0 := by
    have heq : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (huB h))
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hu.contMDiffAt
      contMDiffAt_const heq, laplacian_const]
  have hint := hG.pairing_integrable_compact hGmem X hX
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hrightI : Integrable (fun x => v x * laplacian (LeviCivita g) g u x) μ := by
    have hh := hv.integrable_mul
      ((divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
        (p := 2) (hasCompactSupport_divergence_g g hX))
    change Integrable (fun x => v x * ΔG g ⟨u, hu⟩ x) μ at hh
    simpa only [← laplacian_levi_eq g hu] using hh
  refine ⟨integrable_ballProbability_of_integrable g hg o hR hint,
    integrable_ballProbability_of_integrable g hg o hR hrightI, ?_⟩
  have hleft : (∫ x in riemannianBallOf g o R,
      g.inner x (G x) (gradFun g u x) ∂μ) = ∫ x, g.inner x (G x) (gradFun g u x) ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun x hx => by rw [hgradzero x hx, map_zero]
  have hright : (∫ x in riemannianBallOf g o R,
      v x * laplacian (LeviCivita g) g u x ∂μ) =
      ∫ x, v x * laplacian (LeviCivita g) g u x ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun x hx => by rw [hlapzero x hx, mul_zero]
  have hgreen : (∫ x, g.inner x (G x) (gradFun g u x) ∂μ) =
      -∫ x, v x * laplacian (LeviCivita g) g u x ∂μ := by
    have hh := hG.pairing_eq X hX
    change (∫ x, g.inner x (G x) (gradFun g u x) ∂μ) =
      -∫ x, v x * ΔG g ⟨u, hu⟩ x ∂μ at hh
    simpa only [← laplacian_levi_eq g hu] using hh
  rw [integral_riemannianBallProbability g hg o R hR
      (fun x => g.inner x (G x) (gradFun g u x)),
    integral_riemannianBallProbability g hg o R hR
      (fun x => v x * laplacian (LeviCivita g) g u x)]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  rw [hleft, hright, hgreen, mul_neg]
end DifferentialGeometry
