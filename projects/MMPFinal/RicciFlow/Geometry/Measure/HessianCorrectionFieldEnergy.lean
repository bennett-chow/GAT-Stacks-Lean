/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianCorrection
import DifferentialGeometry.Geometry.Metric.Evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Energy of the correction field from its derivatives

The actual paired correction has finite energy when the profile derivatives,
weighted divergences and covariant accelerations have finite energies.
The explicit quantitative bound works for arbitrary Borel measures.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- The actual correction has finite energy from the six profile, score and connection energies. -/
theorem integrable_pairedHessianCorrection_energy
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (w : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (hBw : Integrable (fun x => (mvfderiv I w x (B x)) ^ 2) μ)
    (hKw : Integrable (fun x => (mvfderiv I w x (K x)) ^ 2) μ)
    (hBd : Integrable (fun x => (weightedDivergence g m B x) ^ 2) μ)
    (hKd : Integrable (fun x => (weightedDivergence g m K x) ^ 2) μ)
    (hBc : Integrable (fun x => g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x))) μ)
    (hKc : Integrable (fun x => g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x))) μ) :
    let Q : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x))))
    Integrable (fun x => g.inner x (Q x) (Q x)) μ ∧
      (∫ x, g.inner x (Q x) (Q x) ∂μ) ≤
        2 * A ^ 2 * ((∫ x, (mvfderiv I w x (B x)) ^ 2 ∂μ) +
          (∫ x, (mvfderiv I w x (K x)) ^ 2 ∂μ)) +
        2 * A ^ 2 * W ^ 2 * ((∫ x, (weightedDivergence g m B x) ^ 2 ∂μ) +
          (∫ x, (weightedDivergence g m K x) ^ 2 ∂μ)) +
        W ^ 2 * ((∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
            ((LeviCivita g).toFun B x (B x)) ∂μ) +
          (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
            ((LeviCivita g).toFun K x (K x)) ∂μ)) := by
  let Q : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => (1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x)))),
      contMDiff_pairedHessianCorrection g hm hm0 w B K⟩
  let R : M → ℝ := fun x =>
    2 * A ^ 2 * ((mvfderiv I w x (B x)) ^ 2 + (mvfderiv I w x (K x)) ^ 2) +
    2 * A ^ 2 * W ^ 2 * ((weightedDivergence g m B x) ^ 2 +
      (weightedDivergence g m K x) ^ 2) +
    W ^ 2 * (g.inner x ((LeviCivita g).toFun B x (B x))
        ((LeviCivita g).toFun B x (B x)) +
      g.inner x ((LeviCivita g).toFun K x (K x))
        ((LeviCivita g).toFun K x (K x)))
  have h₁ := (hBw.add hKw).const_mul (2 * A ^ 2)
  have h₂ := (hBd.add hKd).const_mul (2 * A ^ 2 * W ^ 2)
  have h₃ := (hBc.add hKc).const_mul (W ^ 2)
  simp only [Pi.add_apply] at h₁ h₂ h₃
  have hR : Integrable R μ := by
    convert (h₁.add h₂).add h₃ using 1
  have hb (x : M) : g.inner x (Q x) (Q x) ≤ R x :=
    metric_energy_pairedHessianCorrection_le g m w B K x (hw x) (hB x) (hK x)
  have hQ : Integrable (fun x => g.inner x (Q x) (Q x)) μ := by
    apply hR.mono' (contMDiff_metric_inner g Q Q).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (Q x))]
        using hb x
  refine ⟨hQ, (integral_mono hQ hR hb).trans_eq ?_⟩
  have hadd := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add hBw hKw, integral_add hBd hKd,
    integral_add hBc hKc]
end DifferentialGeometry.Geometry.Operator

