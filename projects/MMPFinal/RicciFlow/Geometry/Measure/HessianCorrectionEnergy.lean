/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianFlux
import RicciFlow.Geometry.Operator.WeightedDivergenceSmooth
import RicciFlow.Analysis.Integration.ProductEnergy

/-!
# Integrability of the paired Hessian correction

Finite gradient and correction energies control the actual first-order
pairing. Its measurability follows from the paired divergence identity and
the summed Hessian contraction. No separate Hessian integrability is used.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [MeasurableSpace M] [BorelSpace M]
/-- Gradient and correction energies produce integrability of the actual first-order pairing. -/
theorem integrable_pairedHessianCorrection_of_energy
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M) :
    let Q : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x))))
    Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) μ →
    Integrable (fun x => w x / 2 *
      (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x))) μ →
    Integrable (fun x => g.inner x (Q x) (Q x)) μ →
    Integrable (fun x => mvfderiv I φ x (Q x)) μ ∧
      (∫ x, |mvfderiv I φ x (Q x)| ∂μ) ≤
        Real.sqrt (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ) *
          Real.sqrt (∫ x, g.inner x (Q x) (Q x) ∂μ) := by
  dsimp only
  intro hφ hC hQ
  let Q : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x))))
  let F := (1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)
  have hd := (contMDiff_weightedDivergence g hm hm0 F).continuous.measurable.aestronglyMeasurable
    (μ := μ)
  have hr : AEStronglyMeasurable (fun x => mvfderiv I φ x (Q x)) μ := by
    apply (hd.sub hC.aestronglyMeasurable).congr
    exact Filter.Eventually.of_forall fun x => by
      change weightedDivergence g m F x - w x / 2 *
        (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) =
        mvfderiv I φ x (Q x)
      dsimp only [F, Q]
      simp only [ContMDiffSection.coe_smul, ContMDiffSection.coe_add]
      rw [weightedDivergence_pairedHessianFlux]
      ring
  apply integrable_and_integral_abs_le_sqrt_mul_of_sq_le hr hφ hQ
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
  exact Filter.Eventually.of_forall fun x => by
    rw [← inner_gradientFun g φ x (Q x)]
    exact g.metric_inner_cauchy_schwarz_sq x _ _
end DifferentialGeometry.Geometry.Operator


