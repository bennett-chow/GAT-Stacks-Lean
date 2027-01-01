/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1CutoffLocalization
import RicciFlow.Analysis.Sobolev.VectorQuotientEnergy

/-! # Weighted cutoff control of the native vector H1 norm -/
noncomputable section
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A scalar cutoff whose squared value and squared physical gradient are controlled
by the original weight controls native H1 by the actual weighted mass and energy. -/
def vectorH1WeightedCutoffBoundContract
    (g : SmoothRiemannianMetric I M) (k φ : M → ℝ)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Ak A B : ℝ) (hAk : 0 ≤ Ak) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hak : ∀ x, |k x| ≤ Ak) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (C₀ C₁ : ℝ≥0) : Prop :=
  let W := vectorH1Mul g φ hφ A B hA hB ha hb
  let K := vectorL2Mul g k hk Ak hAk hak
  let K₁ := tensor11L2Mul g k hk Ak hAk hak
  ∀ a : TensorH1Compl g 1 0,
    let u := TensorH1ComplToTensorL2 g 1 0 a
    let G := tensorCovGradL2Compl g 1 0 a
    ‖W a‖ ^ 2 ≤ ((C₀ : ℝ) + 2 * (C₁ : ℝ)) * ⟪K u, u⟫_ℝ +
      2 * (C₀ : ℝ) * ⟪K₁ G, G⟫_ℝ

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
open private mass energy metric_add_bound from
  RicciFlow.Analysis.Sobolev.VectorH1Multiplier in
private lemma core_weighted_point
    (g : SmoothRiemannianMetric I M) (k φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (C₀ C₁ : ℝ≥0)
    (hval : ∀ x, φ x ^ 2 ≤ (C₀ : ℝ) * k x)
    (hgrad : ∀ x, g.inner x (gradFun g φ x) (gradFun g φ x) ≤ (C₁ : ℝ) * k x)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :
    mass g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U) x +
      energy g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U) x ≤
      ((C₀ : ℝ) + 2 * (C₁ : ℝ)) * (k x * mass g U U x) +
        2 * (C₀ : ℝ) * (k x * energy g U U x) := by
  have hp := metric_add_bound
    (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric)
    ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap
    (φ x • ((LeviCivita g).toFun U.val x).toLinearMap)
  rw [compactTangentMul_rankOne_inner] at hp
  have hm : 0 ≤ mass g U U x := (tangentMetricData g x).metric.inner_nonneg _
  have he : 0 ≤ energy g U U x :=
    (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner_nonneg _
  have hvM := mul_le_mul_of_nonneg_right (hval x) hm
  have hvE := mul_le_mul_of_nonneg_right (hval x) he
  have hgM := mul_le_mul_of_nonneg_right (hgrad x) hm
  have hmass : mass g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U) x =
      φ x ^ 2 * mass g U U x := by
    change g.inner x (φ x • U.val x) (φ x • U.val x) = _
    simp only [mass, map_smul, smul_apply, smul_eq_mul]
    ring
  have henergy : energy g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U) x ≤
      2 * (g.inner x (gradFun g φ x) (gradFun g φ x) * mass g U U x +
        φ x ^ 2 * energy g U U x) := by
    dsimp only [energy, mass]
    rw [compactTangentMul_covariant]
    convert hp using 1
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hmass]
  nlinarith only [henergy, hvM, hvE, hgM]


open private mass energy core_h1_norm integrable_mass integrable_energy from
  RicciFlow.Analysis.Sobolev.VectorH1Multiplier in
open private weighted_mass_core weighted_gradient_core from
  RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
/-- Weighted physical mass and covariant energy control the actual native cutoff H1 norm. -/
theorem vectorH1Mul_weighted_bound_sq
    (g : SmoothRiemannianMetric I M) (k φ : M → ℝ)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Ak A B : ℝ) (hAk : 0 ≤ Ak) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hak : ∀ x, |k x| ≤ Ak) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (C₀ C₁ : ℝ≥0)
    (hval : ∀ x, φ x ^ 2 ≤ (C₀ : ℝ) * k x)
    (hgrad : ∀ x, g.inner x (gradFun g φ x) (gradFun g φ x) ≤ (C₁ : ℝ) * k x) :
    vectorH1WeightedCutoffBoundContract g k φ hk hφ Ak A B hAk hA hB hak ha hb C₀ C₁ := by
  unfold vectorH1WeightedCutoffBoundContract
  intro W K K₁ a
  dsimp only
  refine (denseRange_compactTangentTensorH1 g).induction_on a ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro U
  change ‖vectorH1Mul g φ hφ A B hA hB ha hb
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)‖ ^ 2 ≤
    ((C₀ : ℝ) + 2 * (C₁ : ℝ)) *
      ⟪vectorL2Mul g k hk Ak hAk hak
        (TensorH1ComplToTensorL2 g 1 0
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)),
        TensorH1ComplToTensorL2 g 1 0
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)⟫_ℝ +
    2 * (C₀ : ℝ) *
      ⟪tensor11L2Mul g k hk Ak hAk hak
        (tensorCovGradL2Compl g 1 0
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)),
        tensorCovGradL2Compl g 1 0
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)⟫_ℝ
  rw [vectorH1Mul_core, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    weighted_mass_core, weighted_gradient_core, smoothToTensorH1Compl_apply,
    UniformSpace.Completion.norm_coe, core_h1_norm]
  have hkm : Integrable (fun x => k x * mass g U U x) (riemannianVolumeMeasure I M g) :=
    (integrable_mass g U U).bdd_mul hk.continuous.aestronglyMeasurable (ae_of_all _ hak)
  have hke : Integrable (fun x => k x * energy g U U x) (riemannianVolumeMeasure I M g) :=
    (integrable_energy g U U).bdd_mul hk.continuous.aestronglyMeasurable (ae_of_all _ hak)
  have him := integrable_mass g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U)
  have hie := integrable_energy g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U)
  have hh := integral_mono (him.add hie)
    ((hkm.const_mul ((C₀ : ℝ) + 2 * (C₁ : ℝ))).add (hke.const_mul (2 * (C₀ : ℝ))))
    (core_weighted_point g k φ hφ C₀ C₁ hval hgrad U)
  simp only [Pi.add_apply] at hh
  rw [integral_add him hie,
    integral_add (hkm.const_mul _) (hke.const_mul _), integral_const_mul, integral_const_mul] at hh
  exact hh

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
