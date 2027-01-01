/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Strong cutoff localization in native vector H¹

Physical almost-everywhere cutoff limits and common multiplier bounds imply
strong native limits. Compact support is expressed by actual supported core
approximations, without assigning pointwise values to completed vectors.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)
private abbrev mass (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) (x : M) :=
  g.inner x (U.val x) (U.val x)
private abbrev energy (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) (x : M) :=
  (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun U.val x).toLinearMap ((LeviCivita g).toFun U.val x).toLinearMap

omit [I.Boundaryless] in
private lemma integrable_mass (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) :
    Integrable (mass g U) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U

private lemma integrable_energy (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) :
    Integrable (energy g U) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma mass_nonneg (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) (x : M) :
    0 ≤ mass g U x := (tangentMetricData g x).metric.inner_nonneg _

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma energy_nonneg (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) (x : M) :
    0 ≤ energy g U x := (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner_nonneg _

omit [I.Boundaryless] in
private lemma core_l2_norm (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) :
    ‖(compactTangentTensorEquiv g U : TensorL2 1 0 g)‖ ^ 2 =
      ∫ x, mass g U x ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq]
  have h := inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  simpa only [compactTangentTensorEquiv_apply, mass, Submodule.coe_subtype] using h

private lemma core_gradient_norm (g : SmoothRiemannianMetric I M) (U : Core (I := I) (M := M)) :
    ‖tensorCovGradL2Compl g 1 0 (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)‖ ^ 2 =
      ∫ x, energy g U x ∂riemannianVolumeMeasure I M g := by
  rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    ← real_inner_self_eq_norm_sq, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  change tensorInnerPointwise g 1 1 x
    (TensorRSSpace.toModel ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toSection x))
    (TensorRSSpace.toModel ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toSection x)) = _
  rw [← tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad]
  exact tensorCovDerivPointwiseInner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U x

/-- The existing native vector H¹ norm splits into its true L² mass and covariant-gradient norms. -/
theorem vectorH1_norm_sq_eq_mass_add_covGrad (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 1 0) :
    ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 + ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2 := by
  refine (denseRange_compactTangentTensorH1 g).induction_on a ?_ ?_
  · exact isClosed_eq (continuous_norm.pow 2)
      (((TensorH1ComplToTensorL2 g 1 0).continuous.norm.pow 2).add
        ((tensorCovGradL2Compl g 1 0).continuous.norm.pow 2))
  intro U
  change ‖smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩‖ ^ 2 =
    ‖TensorH1ComplToTensorL2 g 1 0
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)‖ ^ 2 +
    ‖tensorCovGradL2Compl g 1 0 (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)‖ ^ 2
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  have hh := inner_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  rw [real_inner_self_eq_norm_sq] at hh
  rw [core_l2_norm, core_gradient_norm]
  exact hh

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma mass_error (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) (x : M) :
    mass g (compactTangentMul φ hφ U - U) x = (φ x - 1) ^ 2 * mass g U x := by
  change g.inner x (φ x • U.val x - U.val x) (φ x • U.val x - U.val x) = _
  have he : φ x • U.val x - U.val x = (φ x - 1) • U.val x := by rw [sub_smul, one_smul]
  rw [he]
  simp only [map_smul, smul_apply, smul_eq_mul, mass]
  ring

private lemma metric_add_bound {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : MetricFiberData V) (u v : V) :
    D.inner (u + v) (u + v) ≤ 2 * (D.inner u u + D.inner v v) := by
  have hp := D.inner_nonneg (u - v)
  have hc := D.inner_comm u v
  simp only [MetricFiberData.inner, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at *
  nlinarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma covariant_error (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) (x : M) :
    (LeviCivita g).toFun (compactTangentMul φ hφ U - U).val x =
      (mvfderiv I φ x).smulRight (U.val x) + (φ x - 1) • (LeviCivita g).toFun U.val x := by
  have hsum := (LeviCivita g).isCovariantDerivativeOnUniv.add
    ((compactTangentMul φ hφ U - U).val.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
    (U.val.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt (x := x)
  have he : (fun y => (compactTangentMul φ hφ U - U).val y + U.val y) =
      (compactTangentMul φ hφ U).val := by funext y; exact sub_add_cancel _ _
  change (LeviCivita g).toFun
    (fun y => (compactTangentMul φ hφ U - U).val y + U.val y) x = _ at hsum
  rw [he, compactTangentMul_covariant] at hsum
  rw [sub_smul, one_smul]
  exact (eq_sub_iff_add_eq.mpr hsum.symm).trans (by abel)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma energy_error_le (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) (x : M) :
    energy g (compactTangentMul φ hφ U - U) x ≤
      2 * (g.inner x (gradFun g φ x) (gradFun g φ x) * mass g U x +
        (φ x - 1) ^ 2 * energy g U x) := by
  have h := metric_add_bound
    (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric)
    ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap
    ((φ x - 1) • ((LeviCivita g).toFun U.val x).toLinearMap)
  rw [compactTangentMul_rankOne_inner] at h
  dsimp only [energy]
  rw [covariant_error]
  convert h using 1
  simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pow_two, mul_assoc, mass]


private lemma sub_one_sq_le {r A : ℝ} (h : |r| ≤ A) :
    (r - 1) ^ 2 ≤ (A + 1) ^ 2 := by
  have hr := abs_le.mp h
  nlinarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_sq_le (g : SmoothRiemannianMetric I M) (φ : M → ℝ) (B : ℝ)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) (x : M) :
    g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2 := by
  have hn := (tangentMetricData g x).metric.inner_nonneg (gradFun g φ x)
  change 0 ≤ g.inner x (gradFun g φ x) (gradFun g φ x) at hn
  have hs := Real.sq_sqrt hn
  nlinarith [hb x, Real.sqrt_nonneg (g.inner x (gradFun g φ x) (gradFun g φ x))]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_sq_tendsto (g : SmoothRiemannianMetric I M) (χ : ℕ → M → ℝ)
    (x : M) (h : Tendsto (fun n =>
      Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))) atTop (𝓝 0)) :
    Tendsto (fun n => g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) atTop (𝓝 0) := by
  have hs (n : ℕ) : Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ^ 2 =
      g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) :=
    Real.sq_sqrt ((tangentMetricData g x).metric.inner_nonneg (gradFun g (χ n) x))
  simpa only [hs, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h.pow 2

omit [I.Boundaryless] in
/-- Physical compact-core mass errors converge without a finite-volume premise. -/
theorem vectorCutoff_core_mass_tendsto (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (A : ℝ) (ha : ∀ n x, |χ n x| ≤ A)
    (ht : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Tendsto (fun n => ∫ x, g.inner x ((compactTangentMul (χ n) (hχ n) U - U).val x)
      ((compactTangentMul (χ n) (hχ n) U - U).val x) ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 0) := by
  have hd := tendsto_integral_of_dominated_convergence (f := fun _ : M => (0 : ℝ))
    (fun x => (A + 1) ^ 2 * mass g U x)
    (fun n => (integrable_mass g (compactTangentMul (χ n) (hχ n) U - U)).aestronglyMeasurable)
    ((integrable_mass g U).const_mul ((A + 1) ^ 2)) ?_ ?_
  · simpa only [integral_zero] using hd
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg g _ x), mass_error]
    exact mul_le_mul_of_nonneg_right (sub_one_sq_le (ha n x)) (mass_nonneg g U x)
  · filter_upwards [ht] with x hx
    simp only [mass_error]
    simpa using ((hx.sub_const 1).pow 2).mul_const (mass g U x)

/-- Actual covariant-gradient errors on the compact tangent core converge by physical domination. -/
theorem vectorCutoff_core_energy_tendsto (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (A B : ℝ) (ha : ∀ n x, |χ n x| ≤ A)
    (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
    (ht : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
        atTop (𝓝 0))
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Tendsto (fun n => ∫ x,
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (compactTangentMul (χ n) (hχ n) U - U).val x).toLinearMap
        ((LeviCivita g).toFun (compactTangentMul (χ n) (hχ n) U - U).val x).toLinearMap
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  have hi1 : Integrable (fun x => B ^ 2 * mass g U x) (riemannianVolumeMeasure I M g) :=
    (integrable_mass g U).const_mul _
  have hi2 : Integrable (fun x => (A + 1) ^ 2 * energy g U x)
      (riemannianVolumeMeasure I M g) := (integrable_energy g U).const_mul _
  have hi3 : Integrable (fun x => 2 * (B ^ 2 * mass g U x + (A + 1) ^ 2 * energy g U x))
      (riemannianVolumeMeasure I M g) := (hi1.add hi2).const_mul 2
  have hd := tendsto_integral_of_dominated_convergence (f := fun _ : M => (0 : ℝ))
    (fun x => 2 * (B ^ 2 * mass g U x + (A + 1) ^ 2 * energy g U x))
    (fun n => (integrable_energy g (compactTangentMul (χ n) (hχ n) U - U)).aestronglyMeasurable)
    hi3 ?_ ?_
  · simpa only [integral_zero] using hd
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg g _ x)]
    apply (energy_error_le g (χ n) (hχ n) U x).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (grad_sq_le g (χ n) B (hb n) x)
        (mass_nonneg g U x))
        (mul_le_mul_of_nonneg_right (sub_one_sq_le (ha n x)) (energy_nonneg g U x)))
      (by norm_num)
  · filter_upwards [ht, hg] with x hx hxg
    have hl : Tendsto (fun n => 2 *
        (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) * mass g U x +
        (χ n x - 1) ^ 2 * energy g U x)) atTop (𝓝 0) := by
      simpa using (((grad_sq_tendsto g χ x hxg).mul_const (mass g U x)).add
        (((hx.sub_const 1).pow 2).mul_const (energy g U x))).const_mul 2
    exact squeeze_zero (fun n => energy_nonneg g _ x)
      (fun n => energy_error_le g (χ n) (hχ n) U x) hl

private lemma norm_sq_to_tendsto {V : Type*} [NormedAddCommGroup V]
    {f : ℕ → V} {v : V} (h : Tendsto (fun n => ‖f n - v‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h


private lemma bounded_equicontinuous {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ℕ → V →L[ℝ] W) {C : ℝ} (h : ∀ n, ‖T n‖ ≤ C) :
    Equicontinuous (fun n x => T n x) := by
  have he : Equicontinuous (fun n x => T n x) ↔ ∃ C : ℝ, ∀ n, ‖T n‖ ≤ C :=
    (NormedSpace.equicontinuous_TFAE T).out 2 6
  exact he.mpr ⟨C, h⟩

omit [I.Boundaryless] in
private lemma core_l2_sub (g : SmoothRiemannianMetric I M) (U V : Core (I := I) (M := M)) :
    (compactTangentTensorEquiv g (U - V) : TensorL2 1 0 g) =
      (compactTangentTensorEquiv g U : TensorL2 1 0 g) - compactTangentTensorEquiv g V := by
  rw [map_sub, UniformSpace.Completion.coe_sub]

private lemma core_h1_sub (g : SmoothRiemannianMetric I M) (U V : Core (I := I) (M := M)) :
    smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (U - V)⟩ =
      smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩ -
        smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g V⟩ := by
  change smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support (U - V)) = _
  rw [map_sub, map_sub]
  rfl

omit [I.Boundaryless] in
/-- Bounded cutoffs converging physically a.e. to one converge strongly on native vector L². -/
theorem vectorL2Mul_cutoff_tendsto (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ n x, |χ n x| ≤ A)
    (ht : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (u : TensorL2 1 0 g) :
    Tendsto (fun n => vectorL2Mul g (χ n) (hχ n) A hA (ha n) u) atTop (𝓝 u) := by
  have he := bounded_equicontinuous
    (fun n => vectorL2Mul g (χ n) (hχ n) A hA (ha n))
    (fun n => vectorL2Mul_opNorm g (χ n) (hχ n) A hA (ha n))
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (he.isClosed_setOfPred_tendsto continuous_id) ?_
  intro U
  apply norm_sq_to_tendsto
  convert vectorCutoff_core_mass_tendsto g χ hχ A ha ht U using 1
  funext n
  rw [vectorL2Mul_core, ← core_l2_sub, core_l2_norm]

/-- Physical cutoff hypotheses produce whole-sequence convergence on the native H¹ completion. -/
theorem vectorH1Mul_cutoff_tendsto (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ n x, |χ n x| ≤ A)
    (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
    (ht : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
        atTop (𝓝 0)) (a : TensorH1Compl g 1 0) :
    Tendsto (fun n => vectorH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a)
      atTop (𝓝 a) := by
  have he := bounded_equicontinuous
    (fun n => vectorH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n))
    (fun n => vectorH1Mul_opNorm g (χ n) (hχ n) A B hA hB (ha n) (hb n))
  refine (denseRange_compactTangentTensorH1 g).induction_on a
    (he.isClosed_setOfPred_tendsto continuous_id) ?_
  intro U
  apply norm_sq_to_tendsto
  have ht' := (vectorCutoff_core_mass_tendsto g χ hχ A ha ht U).add
    (vectorCutoff_core_energy_tendsto g χ hχ A B ha hb ht hg U)
  have hn (n : ℕ) :
      ‖vectorH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n)
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) -
        smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩‖ ^ 2 =
      (∫ x, mass g (compactTangentMul (χ n) (hχ n) U - U) x ∂riemannianVolumeMeasure I M g) +
      ∫ x, energy g (compactTangentMul (χ n) (hχ n) U - U) x ∂riemannianVolumeMeasure I M g := by
    rw [vectorH1Mul_core, ← core_h1_sub, vectorH1_norm_sq_eq_mass_add_covGrad,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, core_l2_norm, core_gradient_norm]
  simp only [zero_add] at ht'
  convert ht' using 1
  funext n
  exact hn n

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma contraction_core_tendsto (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
    (hg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
        atTop (𝓝 0)) (U : Core (I := I) (M := M)) :
    Tendsto (fun n => vectorL2GradientContraction g (χ n) (hχ n) B hB (hb n)
      (compactTangentTensorEquiv g U : TensorL2 1 0 g)) atTop (𝓝 0) := by
  have hi n := (memLp_compactTangent_contraction g (χ n) (hχ n) U).integrable_sq
  have hc (n : ℕ) (x : M) :=
    DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.g_inner_cauchy_schwarz_sq
      g x (gradFun g (χ n) x) (U.val x)
  have hd := tendsto_integral_of_dominated_convergence (f := fun _ : M => (0 : ℝ))
    (fun x => B ^ 2 * mass g U x) (fun n => (hi n).aestronglyMeasurable)
    ((integrable_mass g U).const_mul (B ^ 2)) ?_ ?_
  · apply norm_sq_to_tendsto
    simpa only [sub_zero, vectorL2GradientContraction_core, raw_norm_sq, integral_zero] using hd
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hc n x).trans (mul_le_mul_of_nonneg_right (grad_sq_le g (χ n) B (hb n) x)
      (mass_nonneg g U x))
  · filter_upwards [hg] with x hx
    have ht : Tendsto (fun n =>
        g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x) * mass g U x) atTop (𝓝 0) := by
      simpa using (grad_sq_tendsto g χ x hx).mul_const (mass g U x)
    exact squeeze_zero (fun _ => sq_nonneg _) (fun n => hc n x) ht

/-- The genuine scalar contraction tends strongly to zero on every native vector L² element. -/
theorem vectorL2GradientContraction_cutoff_tendsto (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
    (hg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
        atTop (𝓝 0)) (u : TensorL2 1 0 g) :
    Tendsto (fun n => vectorL2GradientContraction g (χ n) (hχ n) B hB (hb n) u)
      atTop (𝓝 0) := by
  have he := bounded_equicontinuous
    (fun n => vectorL2GradientContraction g (χ n) (hχ n) B hB (hb n))
    (fun n => vectorL2GradientContraction_opNorm g (χ n) (hχ n) B hB (hb n))
  exact (denseRange_compactTangentTensorL2 g).induction_on u
    (he.isClosed_setOfPred_tendsto continuous_const)
    (contraction_core_tendsto g χ hχ B hB hb hg)


/-- Both physical compact-core errors are integrable before the true native error identities. -/
theorem vectorCutoff_core_error_identities (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    let D := compactTangentMul φ hφ U - U
    Integrable (fun x => g.inner x (D.val x) (D.val x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x =>
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun D.val x).toLinearMap ((LeviCivita g).toFun D.val x).toLinearMap)
      (riemannianVolumeMeasure I M g) ∧
    ‖vectorL2Mul g φ hφ A hA ha (compactTangentTensorEquiv g U : TensorL2 1 0 g) -
      compactTangentTensorEquiv g U‖ ^ 2 =
      ∫ x, g.inner x (D.val x) (D.val x) ∂riemannianVolumeMeasure I M g ∧
    ‖tensorCovGradL2Compl g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) -
      tensorCovGradL2Compl g 1 0
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)‖ ^ 2 =
      ∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun D.val x).toLinearMap ((LeviCivita g).toFun D.val x).toLinearMap
        ∂riemannianVolumeMeasure I M g := by
  dsimp only
  refine ⟨integrable_mass g _, integrable_energy g _, ?_, ?_⟩
  · rw [vectorL2Mul_core, ← core_l2_sub, core_l2_norm]
  · rw [vectorH1Mul_core, ← map_sub, ← core_h1_sub, core_gradient_norm]

/-- The whole native H¹ cutoff error has the exact mass-plus-covariant-energy splitting. -/
theorem vectorH1Mul_error_norm_sq (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 1 0) :
    let v := vectorH1Mul g φ hφ A B hA hB ha hb a
    ‖v - a‖ ^ 2 =
      ‖TensorH1ComplToTensorL2 g 1 0 v - TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 +
      ‖tensorCovGradL2Compl g 1 0 v - tensorCovGradL2Compl g 1 0 a‖ ^ 2 := by
  simpa only [map_sub] using vectorH1_norm_sq_eq_mass_add_covGrad g
    (vectorH1Mul g φ hφ A B hA hB ha hb a - a)

/-- A native multiplier has a produced sequence of actual compact cores supported in its support. -/
theorem vectorH1Mul_exists_supported_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 1 0) :
    ∃ U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ k, tsupport (U k).val ⊆ tsupport φ) ∧
      Tendsto (fun k => smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (U k)⟩)
        atTop (𝓝 (vectorH1Mul g φ hφ A B hA hB ha hb a)) := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_compactTangentTensorH1 g) a)
  choose U hU using hv
  have hUt : Tendsto (fun k => smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (U k)⟩)
      atTop (𝓝 a) := by
    convert ht using 1
    funext k
    exact hU k
  refine ⟨fun k => compactTangentMul φ hφ (U k), ?_, ?_⟩
  · intro k
    exact tsupport_smul_subset_left φ (fun x => (U k).val x)
  · exact vectorH1Mul_tendsto_core g φ hφ A B hA hB ha hb U a hUt

/-- Support localization is closure of actual supported core images, not a multiplier range. -/
theorem vectorH1Mul_mem_supported_core_closure (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 1 0) :
    vectorH1Mul g φ hφ A B hA hB ha hb a ∈ closure
      ((fun U : compactlySupportedSmoothTangentSections (I := I) (M := M) =>
        smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) ''
        {U | tsupport U.val ⊆ tsupport φ}) := by
  obtain ⟨U, hU, ht⟩ := vectorH1Mul_exists_supported_core g φ hφ A B hA hB ha hb a
  exact isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun k => subset_closure ⟨U k, hU k, rfl⟩)

private lemma compact_uniform_of_equicontinuous {V W : Type*}
    [TopologicalSpace V] [UniformSpace W] (T : ℕ → V → W) (f : V → W)
    (he : Equicontinuous T) (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (f x)))
    {K : Set V} (hK : IsCompact K) : TendstoUniformlyOn T f atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heK : Equicontinuous (fun n (x : K) => T n x) :=
    (equicontinuous_restrict_iff T).mpr (he.equicontinuousOn K)
  rw [tendstoUniformlyOn_iff_restrict]
  have hu := (heK.tendsto_uniformFun_iff_pi atTop (fun x : K => f x)).mpr
    (tendsto_pi_nhds.mpr fun x => ht x)
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hu

/-- Native H¹ cutoff convergence is uniform on compact subsets, without an operator-norm claim. -/
theorem vectorH1Mul_cutoff_tendstoUniformlyOn (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ n x, |χ n x| ≤ A)
    (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
    (ht : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
        atTop (𝓝 0)) {K : Set (TensorH1Compl g 1 0)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n a => vectorH1Mul g (χ n) (hχ n) A B hA hB (ha n) (hb n) a)
      (fun a => a) atTop K :=
  compact_uniform_of_equicontinuous _ _
    (bounded_equicontinuous _ (fun n => vectorH1Mul_opNorm g (χ n) (hχ n) A B hA hB (ha n) (hb n)))
    (vectorH1Mul_cutoff_tendsto g χ hχ A B hA hB ha hb ht hg) hK

/-- The scalar contractions converge uniformly to zero on compact native L² subsets. -/
theorem vectorL2GradientContraction_cutoff_tendstoUniformlyOn (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n x, Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)) ≤ B)
    (hg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun n => Real.sqrt (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x)))
        atTop (𝓝 0)) {K : Set (TensorL2 1 0 g)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n u => vectorL2GradientContraction g (χ n) (hχ n) B hB (hb n) u)
      (fun _ => 0) atTop K :=
  compact_uniform_of_equicontinuous _ _
    (bounded_equicontinuous _
      (fun n => vectorL2GradientContraction_opNorm g (χ n) (hχ n) B hB (hb n)))
    (vectorL2GradientContraction_cutoff_tendsto g χ hχ B hB hb hg) hK

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
