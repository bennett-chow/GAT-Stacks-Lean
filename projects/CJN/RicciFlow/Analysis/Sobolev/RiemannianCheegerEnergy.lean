/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianAsymptoticLipschitz
import RicciFlow.Analysis.Sobolev.CheegerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.CompactLipschitzStrongH1
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! Identification of metric Cheeger energy on the canonical Riemannian scalar
H1 completion. Compact smooth tests give continuous dual lower bounds, while
smooth density gives the upper bound. The factor one half is retained.

Compact Lipschitz functions inherit the exact classical gradient energy from
their actual H1 representatives. No completeness, finite total volume, or
pointwise slope identity for nonsmooth functions is assumed. Identification
of the full finite-energy domain and convergence across varying spaces are
separate results. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology BoundedContinuousFunction
  RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open RicciFlow.Analysis.Estimates
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.DivergenceTheorem Tensor0SBundle
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
section NormedModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The metric preenergy of a smooth function is half its actual gradient energy.
Both nonnegative integrals may be infinite. -/
theorem lipschitzPreEnergy_eq_half_gradientEnergy
    [MeasurableSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (μ : Measure M) :
    lipschitzPreEnergy μ f =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, ENNReal.ofReal (normGradSqFun g f x) ∂μ := by
  rw [lipschitzPreEnergy, lintegral_asymptoticLipschitz_sq_eq_lintegral_normGradSq g hmetric hf]

/-- Compact smooth functions bound the relaxed energy from above for any
Borel measure finite on compact sets. -/
theorem cheegerEnergy_le_half_gradientEnergy_of_smooth_compactSupport
    [MeasurableSpace M] [BorelSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    cheegerEnergy μ ((hf.continuous.memLp_of_hasCompactSupport hc : MemLp f 2 μ).toLp f) ≤
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, ENNReal.ofReal (normGradSqFun g f x) ∂μ := by
  let F := ofCompactSupport f hf.continuous hc
  obtain ⟨K, _, hK⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hf.of_le (by simp)) hc
  have hLip : LipschitzWith K F := fun x y => by
    change edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y
    simpa only [hmetric] using hK x y
  have hm : MemLp F 2 μ := hf.continuous.memLp_of_hasCompactSupport hc
  exact (cheegerEnergy_le_lipschitzPreEnergy F hLip hm).trans_eq
    (lipschitzPreEnergy_eq_half_gradientEnergy g hmetric hf μ)

section RiemannianVolume
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem cheegerEnergy_tensorH1ScalarLp_le
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : TensorH1Compl g 0 0) :
    cheegerEnergy (riemannianVolumeMeasure I M g) (tensorH1ScalarLpNoncompact g u) ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖tensorCovGradL2Compl g 0 0 u‖ ^ 2) := by
  let μ := riemannianVolumeMeasure I M g
  let A := tensorH1ScalarLpNoncompact g
  let B := tensorCovGradL2Compl g 0 0
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_smoothToTensorH1Compl g 0 0 u)
  choose S hSv using hv
  have hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 u) := by
    simpa only [hSv] using hvlim
  have hscalar := A.continuous.continuousAt.tendsto.comp hS
  have hgrad := (B.continuous.continuousAt.tendsto.comp hS).norm.pow 2
  have henergy : Tendsto (fun n => (2 : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (‖B (smoothToTensorH1Compl g 0 0 (S n))‖ ^ 2)) atTop
      (𝓝 ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖B u‖ ^ 2))) := by
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto _ |>.comp hgrad)
      (Or.inr (by norm_num))
  have hbound (n : ℕ) : cheegerEnergy μ (A (smoothToTensorH1Compl g 0 0 (S n))) ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖B (smoothToTensorH1Compl g 0 0 (S n))‖ ^ 2) := by
    let f := TensorRSField.scalar0 (S n).toCcTensor.toSection
    have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := TensorRSField.scalar0_smooth _
    have hc : HasCompactSupport f := SmoothCcTensor.hasCompactSupport_scalar0 g _
    obtain ⟨K, _, hK⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
      g (hf.of_le (by simp)) hc
    have hi := integrable_normGradSq_compact_lipschitz g hK hc
    have h := cheegerEnergy_le_half_gradientEnergy_of_smooth_compactSupport
      g hmetric hf hc μ
    change cheegerEnergy μ (tensorH1ScalarLpNoncompact g
      (smoothToTensorH1Compl g 0 0 (S n))) ≤ _
    rw [tensorH1ScalarLpNoncompact_smooth]
    dsimp only [B]
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.norm_coe, scalar_covGrad_norm_sq_energy_noncompact]
    change cheegerEnergy μ ((SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2).toLp f) ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∫ x, normGradSqFun g f x ∂μ)
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (normGradSqFun_nonneg g f))]
    exact h
  exact (cheegerEnergy_le_liminf hscalar).trans
    ((liminf_le_liminf (Eventually.of_forall hbound)).trans henergy.liminf_eq.le)

private theorem smooth_test_dual_le_lipschitzPreEnergy
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ) :
    ENNReal.ofReal (-(∫ x, f x * divergenceG g (gradG g ⟨ψ, hψ⟩) x
      ∂riemannianVolumeMeasure I M g) -
      (∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) / 2) ≤
        lipschitzPreEnergy (riemannianVolumeMeasure I M g) f := by
  let μ := riemannianVolumeMeasure I M g
  by_cases htop : lipschitzPreEnergy μ f = (∞ : ℝ≥0∞)
  · rw [htop]; exact le_top
  have hLf : ∀ x y, edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hLip x y
  have hsfin : (∫⁻ x, Metric.asymptoticLipschitz f x ^ 2 ∂μ) ≠ (∞ : ℝ≥0∞) := by
    intro h
    simp [lipschitzPreEnergy, h] at htop
  have hgrad := lintegral_normGradSq_le_lintegral_asymptoticLipschitz_sq g hmetric f μ
  have hfin := ne_top_of_le_ne_top hsfin hgrad
  have hi : Integrable (normGradSqFun g f) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hLf))
      (Eventually.of_forall (normGradSqFun_nonneg g f))).mp hfin
  obtain ⟨L, _, hL⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hψ.of_le (by simp)) hc
  have hψi := integrable_normGradSq_compact_lipschitz g hL hc
  let X := gradG g ⟨ψ, hψ⟩
  have hX : HasCompactSupport X := hasCompactSupport_grad_g g _ hc
  obtain ⟨hp, he⟩ :=
    integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
      g X hX hLf
  have hp' : Integrable (fun x => g.inner x (gradFun g f x) (X x)) μ := by
    convert hp using 1
    funext x
    exact inner_gradFun g f x (X x)
  have hyoung (x : M) : g.inner x (gradFun g f x) (X x) ≤
      (normGradSqFun g f x + normGradSqFun g ψ x) / 2 := by
    have h := metric_inner_self_nonneg g x (gradFun g f x - X x)
    simp only [map_sub, sub_apply] at h
    rw [g.symm x (X x) (gradFun g f x)] at h
    change g.inner x (gradFun g f x) (X x) ≤
      (g.inner x (gradFun g f x) (gradFun g f x) + g.inner x (X x) (X x)) / 2
    linarith
  have hInt := integral_mono hp' ((hi.add hψi).div_const 2) hyoung
  rw [integral_div] at hInt
  simp only [Pi.add_apply] at hInt
  rw [integral_add hi hψi] at hInt
  have hpair : (∫ x, g.inner x (gradFun g f x) (X x) ∂μ) =
      -(∫ x, f x * divergenceG g X x ∂μ) := by
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => inner_gradFun g f x (X x)
  rw [hpair] at hInt
  have hb : -(∫ x, f x * divergenceG g X x ∂μ) -
      (∫ x, normGradSqFun g ψ x ∂μ) / 2 ≤ (∫ x, normGradSqFun g f x ∂μ) / 2 := by
    linarith
  apply (ENNReal.ofReal_le_ofReal hb).trans
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    div_eq_mul_inv, mul_comm, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (normGradSqFun_nonneg g f))]
  exact mul_le_mul le_rfl hgrad bot_le bot_le

/-- Every compact smooth test gives a lower bound for the actual relaxed energy. -/
theorem smooth_test_dual_le_cheegerEnergy
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ) :
    ENNReal.ofReal (-(∫ x, u x * divergenceG g (gradG g ⟨ψ, hψ⟩) x
      ∂riemannianVolumeMeasure I M g) -
      (∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) / 2) ≤
        cheegerEnergy (riemannianVolumeMeasure I M g) u := by
  let μ := riemannianVolumeMeasure I M g
  let X := gradG g ⟨ψ, hψ⟩
  have hX : HasCompactSupport X := hasCompactSupport_grad_g g _ hc
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hdiv : MemLp (divergenceG g X) 2 μ :=
    (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hX)
  let F := hdiv.toLp (divergenceG g X)
  have hident (v : Lp ℝ 2 μ) :
      ⟪F, v⟫_ℝ = ∫ x, v x * divergenceG g X x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hdiv] with x hx
    rw [show F x = divergenceG g X x from hx]
    rfl
  let Φ : Lp ℝ 2 μ → ℝ≥0∞ := fun v => ENNReal.ofReal
    (-⟪F, v⟫_ℝ - (∫ x, normGradSqFun g ψ x ∂μ) / 2)
  have hΦ : Continuous Φ :=
    ENNReal.continuous_ofReal.comp ((continuous_const.inner continuous_id).neg.sub continuous_const)
  have hminor : Φ ≤ boundedLipschitzEnergy μ := by
    intro v
    apply le_iInf fun f => le_iInf fun K => le_iInf fun hK =>
      le_iInf fun hf => le_iInf fun heq => ?_
    rw [← heq]
    have hi : ⟪F, hf.toLp f⟫_ℝ = ∫ x, f x * divergenceG g X x ∂μ := by
      rw [hident]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hf] with x hx
      rw [hx]
    change ENNReal.ofReal (-⟪F, hf.toLp f⟫_ℝ - _) ≤ _
    rw [hi]
    exact smooth_test_dual_le_lipschitzPreEnergy g hmetric hK hψ hc
  have h := Metric.le_lowerSemicontinuousRelaxation hΦ.lowerSemicontinuous hminor u
  change ENNReal.ofReal (-⟪F, u⟫_ℝ - _) ≤ _ at h
  rwa [hident] at h

private theorem half_gradientEnergy_tensorH1ScalarLp_le
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : TensorH1Compl g 0 0) :
    (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖tensorCovGradL2Compl g 0 0 u‖ ^ 2) ≤
      cheegerEnergy (riemannianVolumeMeasure I M g) (tensorH1ScalarLpNoncompact g u) := by
  let μ := riemannianVolumeMeasure I M g
  let A := tensorH1ScalarLpNoncompact g
  let B := tensorCovGradL2Compl g 0 0
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_smoothToTensorH1Compl g 0 0 u)
  choose S hSv using hv
  have hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 u) := by
    simpa only [hSv] using hvlim
  have hB := B.continuous.continuousAt.tendsto.comp hS
  have hreal : Tendsto (fun n =>
      ⟪B u, B (smoothToTensorH1Compl g 0 0 (S n))⟫_ℝ -
      ‖B (smoothToTensorH1Compl g 0 0 (S n))‖ ^ 2 / 2)
      atTop (𝓝 (‖B u‖ ^ 2 / 2)) := by
    have hconst : Tendsto (fun _ : ℕ => B u) atTop (𝓝 (B u)) := tendsto_const_nhds
    have he : ⟪B u, B u⟫_ℝ - ‖B u‖ ^ 2 / 2 = ‖B u‖ ^ 2 / 2 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    simpa only [Function.comp_apply, he] using
      (hconst.inner hB).sub (hB.norm.pow 2 |>.div_const 2)
  have hlim := ENNReal.continuous_ofReal.tendsto _ |>.comp hreal
  have he : ENNReal.ofReal (‖B u‖ ^ 2 / 2) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖B u‖ ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  rw [he] at hlim
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hnorm : ‖B (smoothToTensorH1Compl g 0 0 (S n))‖ ^ 2 =
      ∫ x, normGradSqFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x ∂μ := by
    dsimp only [B]
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.norm_coe, scalar_covGrad_norm_sq_energy_noncompact]
    rfl
  change ENNReal.ofReal (⟪tensorCovGradL2Compl g 0 0 u,
    tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 (S n))⟫_ℝ - _) ≤ _
  rw [hnorm, tensorH1_derivative_pairing_integration_by_parts]
  exact smooth_test_dual_le_cheegerEnergy g hmetric (A u)
    (TensorRSField.scalar0_smooth _) (SmoothCcTensor.hasCompactSupport_scalar0 g _)

/-- On the canonical scalar H1 completion, the metric relaxation is exactly
half the squared norm of the canonical covariant derivative. -/
theorem cheegerEnergy_tensorH1ScalarLp_eq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : TensorH1Compl g 0 0) :
    cheegerEnergy (riemannianVolumeMeasure I M g) (tensorH1ScalarLpNoncompact g u) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖tensorCovGradL2Compl g 0 0 u‖ ^ 2) :=
  le_antisymm (cheegerEnergy_tensorH1ScalarLp_le g hmetric u)
    (half_gradientEnergy_tensorH1ScalarLp_le g hmetric u)

end RiemannianVolume
end NormedModel

section InnerProductModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
private local instance : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isLocallyFiniteMeasure g

/-- Relaxed energy of a compact Lipschitz function equals its actual gradient
energy. No equality of the unrelaxed local slope and the derivative is assumed. -/
theorem cheegerEnergy_eq_half_gradientEnergy_of_compact_lipschitz
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) (hc : HasCompactSupport f) :
    cheegerEnergy (riemannianVolumeMeasure I M g)
      ((hLip.continuous.memLp_of_hasCompactSupport hc :
        MemLp f 2 (riemannianVolumeMeasure I M g)).toLp f) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) := by
  have hLf : ∀ x y, edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hLip x y
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hLf hc
  have he := tensorH1_compact_lipschitz_self_energy g hLf hc v hv
  have hm : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    hLip.continuous.memLp_of_hasCompactSupport hc
  have hclass : tensorH1ScalarLpNoncompact g v = hm.toLp f := by
    apply Lp.ext
    exact hv.trans (MemLp.coeFn_toLp hm).symm
  rw [← hclass, cheegerEnergy_tensorH1ScalarLp_eq g hmetric, he]

end InnerProductModel
end RicciFlow.Analysis.Sobolev
