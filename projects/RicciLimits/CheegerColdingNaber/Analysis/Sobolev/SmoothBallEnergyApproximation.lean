/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.LocalLipschitzStrongH1
import CheegerColdingNaber.Analysis.Sobolev.GradientEnergyConvergence
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Smooth compact approximants preserve actual normalized ball energy. -/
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

/-- Intrinsic Lipschitz functions admit smooth compact approximants with
vanishing actual ball-probability mean-square error and converging normalized
actual gradient energies. No Ricci hypothesis is needed for this smoothing. -/
theorem exists_smooth_ball_energy_approximation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∃ F : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n)) ∧
      (∀ n, HasCompactSupport (F n)) ∧
      Tendsto (fun n => ∫⁻ x : riemannianClosedBallOf g o R, ‖F n x - f x‖ₑ ^ 2
        ∂(riemannianBallProbability g hg o R hR : Measure _)) atTop (𝓝 0) ∧
      Tendsto (fun n => (∫ x in riemannianBallOf g o R, normGradSqFun g (F n) x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) atTop
        (𝓝 ((∫ x in riemannianBallOf g o R, normGradSqFun g f x
          ∂riemannianVolumeMeasure I M g) /
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R))) := by
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o R
  have hK : IsCompact K := hg.closedEBall_isCompact o R
  let ν := μ[|riemannianBallOf g o R]
  let c := (μ (riemannianBallOf g o R))⁻¹
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsProbabilityMeasure ν := isProbabilityMeasure_cond_riemannianBall g hg o hR
  have hc : c ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (riemannianBall_volume_ne_zero_ne_top g hg o hR).1
  have hle : ν ≤ c • μ.restrict K := by
    dsimp only [ν, c, ProbabilityTheory.cond]
    gcongr
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  obtain ⟨F, hF, hFc, hs, hgrad⟩ :=
    exists_local_smooth_strongH1_approx_of_lipschitz g hf hK
  have hGmem (n : ℕ) :
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g (F n) x) (gradFun g (F n) x))) 2 ν :=
    ((memLp_metric_grad_of_compactSupport g (hF n) (hFc n) 2).mono_measure
      μ.restrict_le_self).of_measure_le_smul hc hle
  have hgfmem : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))
      2 ν := by
    have hm := normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hf)
    have hsqrt := Real.continuous_sqrt.comp_aestronglyMeasurable hm
    have hsqrtν : AEStronglyMeasurable
        (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) ν :=
      hsqrt.restrict.smul_measure _
    apply MemLp.of_bound hsqrtν (L : ℝ)
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact grad_norm_le_lip_all g hf
  have henergy := tendsto_integral_metric_energy_of_eLpNorm_two g hGmem hgfmem
    (tendsto_eLpNorm_zero_of_measure_le_smul hc hle hgrad)
  have hscalar := tendsto_eLpNorm_zero_of_measure_le_smul hc hle hs
  have heq (n : ℕ) :
      (∫⁻ x : riemannianClosedBallOf g o R, ‖F n x - f x‖ₑ ^ 2
        ∂(riemannianBallProbability g hg o R hR : Measure _)) =
        eLpNorm (fun x => F n x - f x) 2 ν ^ 2 := by
    rw [lintegral_riemannianBallProbability g hg o R hR (fun x => ‖F n x - f x‖ₑ ^ 2)]
    have hm : AEStronglyMeasurable (fun x => F n x - f x) ν :=
      ((hF n).continuous.sub (intrinsic_lip_cont g hf)).aestronglyMeasurable
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hm).symm
  refine ⟨F, hF, hFc, ?_, ?_⟩
  · simpa only [heq, zero_pow (by norm_num : 2 ≠ 0)] using
      (ENNReal.Tendsto.pow (n := 2) hscalar)
  · have hn (v : M → ℝ) : (∫ x, normGradSqFun g v x ∂ν) =
        (∫ x in riemannianBallOf g o R, normGradSqFun g v x ∂μ) /
          μ.real (riemannianBallOf g o R) := by
      simp only [ν, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
    change Tendsto (fun n => ∫ x, normGradSqFun g (F n) x ∂ν)
      atTop (𝓝 (∫ x, normGradSqFun g f x ∂ν)) at henergy
    simpa only [hn] using henergy

/-- A prescribed positive tolerance permits one actual smooth compact
replacement with controlled mean-square error and normalized gradient energy. -/
theorem exists_smooth_ball_energy_replacement
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧
      (∫⁻ x : riemannianClosedBallOf g o R, ‖F x - f x‖ₑ ^ 2
        ∂(riemannianBallProbability g hg o R hR : Measure _)) ≤ ENNReal.ofReal ε ∧
      (∫ x in riemannianBallOf g o R, normGradSqFun g F x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤
        (∫ x in riemannianBallOf g o R, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) + ε := by
  obtain ⟨F, hF, hc, hs, hE⟩ := exists_smooth_ball_energy_approximation g hg o hR hf
  obtain ⟨n, hn, he⟩ := ((hs.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).and
    (hE.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  exact ⟨F n, hF n, hc n, hn.le, he.le⟩
end DifferentialGeometry
