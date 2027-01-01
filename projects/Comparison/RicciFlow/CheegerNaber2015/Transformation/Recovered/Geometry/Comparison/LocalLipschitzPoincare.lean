/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalLipschitzStrongH1
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.GradientEnergyConvergence
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Local normalized Poincare for actual Lipschitz functions and actual gradients.
Source: Cheeger--Colding1996 Theorem2.11 and Remark2.82, through the proved
smooth segment inequality and strong local Sobolev approximation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart Analysis.Parabolic.TensorSpectral
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Normalized local Poincare holds for an arbitrary intrinsic Lipschitz function,
with its actual gradient and only local Ricci control on the triple ball. -/
theorem integral_cond_sub_ball_average_sq_le_gradient_sq_lipschitz
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    (∫ x, (f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)) *
      ∫ y, g.inner y (gradFun g f y) (gradFun g f y)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o (3 * r)
  have hK : IsCompact K := hg.closedEBall_isCompact o (3 * r)
  let ν (s : ℝ) := μ[|riemannianBallOf g o s]
  let c (s : ℝ) := (μ (riemannianBallOf g o s))⁻¹
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hprob {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (ν s) :=
    isProbabilityMeasure_cond_riemannianBall g hg o hs
  have hc {s : ℝ} (hs : 0 < s) : c s ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (riemannianBall_volume_ne_zero_ne_top g hg o hs).1
  have hsub {s : ℝ} (hs : s ≤ 3 * r) : riemannianBallOf g o s ⊆ K := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal s from hx).le.trans
      (ENNReal.ofReal_le_ofReal hs)
  have hle {s : ℝ} (hs : s ≤ 3 * r) : ν s ≤ c s • μ.restrict K := by
    dsimp only [ν, c, ProbabilityTheory.cond]
    gcongr
    exact hsub hs
  obtain ⟨F, hF, hFc, hscalar, hgradient⟩ :=
    exists_local_smooth_strongH1_approx_of_lipschitz g hf hK
  have hfcont := intrinsic_lip_cont g hf
  have hfmem {s : ℝ} (hs : 0 < s) (hsr : s ≤ 3 * r) : MemLp f 2 (ν s) := by
    let : IsProbabilityMeasure (ν s) := hprob hs
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hfcont.continuousOn
    apply MemLp.of_bound hfcont.aestronglyMeasurable B
    exact ProbabilityTheory.ae_cond_of_forall_mem
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
      (fun x hx => hB x (hsub hsr hx))
  have hFmem (n : ℕ) {s : ℝ} (hs : 0 < s) (hsr : s ≤ 3 * r) :
      MemLp (F n) 2 (ν s) :=
    (((hF n).continuous.memLp_of_hasCompactSupport (hFc n)).mono_measure
      μ.restrict_le_self).of_measure_le_smul (hc hs) (hle hsr)
  have hGmem (n : ℕ) {s : ℝ} (hs : 0 < s) (hsr : s ≤ 3 * r) :
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g (F n) x) (gradFun g (F n) x))) 2
        (ν s) :=
    ((memLp_metric_grad_of_compactSupport g (hF n) (hFc n) 2).mono_measure
      μ.restrict_le_self).of_measure_le_smul (hc hs) (hle hsr)
  have hgfmem {s : ℝ} (hs : 0 < s) :
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (ν s) := by
    let : IsProbabilityMeasure (ν s) := hprob hs
    have hm := normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hf)
    have hsqrt := Real.continuous_sqrt.comp_aestronglyMeasurable hm
    have hsqrtν : AEStronglyMeasurable
        (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) (ν s) :=
      hsqrt.restrict.smul_measure _
    apply MemLp.of_bound hsqrtν (L : ℝ)
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact grad_norm_le_lip_all g hf
  have hsr : r ≤ 3 * r := by linarith
  have hr3 : 0 < 3 * r := by positivity
  let : IsProbabilityMeasure (ν r) := hprob hr
  have hvar := tendsto_integral_variance_of_eLpNorm_two
    (fun n => hFmem n hr hsr) (hfmem hr hsr)
    (tendsto_eLpNorm_zero_of_measure_le_smul (hc hr) (hle hsr) hscalar)
  have henergy := tendsto_integral_metric_energy_of_eLpNorm_two g
    (fun n => hGmem n hr3 le_rfl) (hgfmem hr3)
    (tendsto_eLpNorm_zero_of_measure_le_smul (hc hr3) (hle le_rfl) hgradient)
  apply le_of_tendsto_of_tendsto' hvar (henergy.const_mul _) (fun n => ?_)
  exact integral_cond_sub_ball_average_sq_le_gradient_sq g hg hn o hq hr
    (ρ := 4 * r) (by linarith) hRic ((hF n).of_le (by simp)).contMDiffOn
end DifferentialGeometry
