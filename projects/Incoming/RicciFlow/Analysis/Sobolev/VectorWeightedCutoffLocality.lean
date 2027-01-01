/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorQuotientEnergy

/-! # Exact weighted cutoff locality and sharp covariant energy comparison -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Localizing by a cutoff equal to one near the weight does not alter that weighted energy. -/
def nativeVectorWeightedCutoffLocalityContract
    (g : SmoothRiemannianMetric I M) (φ ψ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aφ Aψ Aχ Bχ : ℝ) (hAφ : 0 ≤ Aφ) (hAψ : 0 ≤ Aψ)
    (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haψ : ∀ x, |ψ x| ≤ Aψ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bχ) : Prop :=
  let G := tensorCovGradL2Compl g 1 0
  let W := vectorH1Mul g χ hχ Aχ Bχ hAχ hBχ haχ hbχ
  let Q := fun a : TensorH1Compl g 1 0 => ⟪tensor11L2Mul g φ hφ Aφ hAφ haφ (G a), G a⟫_ℝ
  let P := fun a : TensorH1Compl g 1 0 => ⟪tensor11L2Mul g ψ hψ Aψ hAψ haψ (G a), G a⟫_ℝ
  ∀ a : TensorH1Compl g 1 0, Q (W a) = Q a ∧ Q (W a) ≤ P a

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection

omit [I.Boundaryless] in
open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
private lemma core_locality (g : SmoothRiemannianMetric I M) (φ χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    (∫ x, φ x * coreEnergy g (compactTangentMul χ hχ X) (compactTangentMul χ hχ X) x
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, φ x * coreEnergy g X X x ∂riemannianVolumeMeasure I M g := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : φ x = 0
    · simp only [hx, zero_mul]
    have he : (compactTangentMul χ hχ X).val =ᶠ[𝓝 x] X.val := by
      filter_upwards [hnear x (subset_tsupport φ hx)] with y hy
      change χ y • X.val y = X.val y
      rw [hy, one_smul]
    have hd := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (compactTangentMul χ hχ X).val.mdifferentiableAt X.val.mdifferentiableAt univ_mem he
    dsimp only [coreEnergy]
    rw [hd]

open private coreEnergy weighted_gradient_core from
  RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
/-- A cutoff equal to one near the weighted support retains the exact energy and sharp order. -/
theorem vectorH1Mul_weighted_locality
    (g : SmoothRiemannianMetric I M) (φ ψ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aφ Aψ Aχ Bχ : ℝ) (hAφ : 0 ≤ Aφ) (hAψ : 0 ≤ Aψ)
    (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haψ : ∀ x, |ψ x| ≤ Aψ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bχ)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (horder : ∀ x, φ x ≤ ψ x) :
    nativeVectorWeightedCutoffLocalityContract g φ ψ χ hφ hψ hχ Aφ Aψ Aχ Bχ
      hAφ hAψ hAχ hBχ haφ haψ haχ hbχ := by
  unfold nativeVectorWeightedCutoffLocalityContract
  intro G W Q P a
  have heq (z : TensorH1Compl g 1 0) : Q (W z) = Q z := by
    refine (denseRange_compactTangentTensorH1 g).induction_on z
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    let u := smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩
    have hW : W u = smoothToTensorH1Compl g 1 0
        ⟨compactTangentTensorEquiv g (compactTangentMul χ hχ X)⟩ :=
      vectorH1Mul_core g χ hχ Aχ Bχ hAχ hBχ haχ hbχ X
    have ht := congrArg Q hW
    exact ht.trans ((weighted_gradient_core g φ hφ Aφ hAφ haφ
      (compactTangentMul χ hχ X)).trans ((core_locality g φ χ hχ hnear X).trans
        (weighted_gradient_core g φ hφ Aφ hAφ haφ X).symm))
  have hle (z : TensorH1Compl g 1 0) : Q z ≤ P z := by
    refine (denseRange_compactTangentTensorH1 g).induction_on z
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro X
    have hi : Integrable (fun x => coreEnergy g X X x) (riemannianVolumeMeasure I M g) :=
      integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support X X
    have hφi := hi.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ haφ)
    have hψi := hi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ haψ)
    have hm : (∫ x, φ x * coreEnergy g X X x ∂riemannianVolumeMeasure I M g) ≤
        ∫ x, ψ x * coreEnergy g X X x ∂riemannianVolumeMeasure I M g := by
      apply integral_mono hφi hψi
      intro x
      exact mul_le_mul_of_nonneg_right (horder x)
        ((MetricFiberData.hom (tangentMetricData g x).metric
          (tangentMetricData g x).metric).inner_nonneg _)
    exact (weighted_gradient_core g φ hφ Aφ hAφ haφ X).le.trans
      (hm.trans (weighted_gradient_core g ψ hψ Aψ hAψ haψ X).symm.le)
  exact ⟨heq a, (heq a).le.trans (hle a)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
