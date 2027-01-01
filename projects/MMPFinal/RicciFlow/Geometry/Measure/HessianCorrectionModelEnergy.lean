/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianCorrectionModel
import DifferentialGeometry.Geometry.Metric.Evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Energy of the actual correction minus its model

Finite squared scalar flux defects and covariant-acceleration energies
produce integrability and an energy bound for the actual difference.
The individual correction field need not be separately in L2.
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
/-- Scalar flux defects and acceleration energies produce the actual L2 correction-model error. -/
theorem integrable_pairedHessianCorrection_sub_model_energy
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (w s t : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (heB : Integrable
      (fun x => (weightedDivergence g m (multiplySmoothVectorField w B) x - s x) ^ 2) μ)
    (heK : Integrable
      (fun x => (weightedDivergence g m (multiplySmoothVectorField w K) x - t x) ^ 2) μ)
    (hcB : Integrable (fun x => g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x))) μ)
    (hcK : Integrable (fun x => g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x))) μ) :
    let Q : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x))))
    let V : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) • (s x • B x + t x • K x)
    Integrable (fun x => g.inner x (Q x - V x) (Q x - V x)) μ ∧
      (∫ x, g.inner x (Q x - V x) (Q x - V x) ∂μ) ≤
        A ^ 2 * ((∫ x,
          (weightedDivergence g m (multiplySmoothVectorField w B) x - s x) ^ 2 ∂μ) +
          (∫ x, (weightedDivergence g m (multiplySmoothVectorField w K) x - t x) ^ 2 ∂μ)) +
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
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (1 / 2 : ℝ) • (multiplySmoothVectorField s B + multiplySmoothVectorField t K)
  let R : M → ℝ := fun x =>
    A ^ 2 * ((weightedDivergence g m (multiplySmoothVectorField w B) x - s x) ^ 2 +
      (weightedDivergence g m (multiplySmoothVectorField w K) x - t x) ^ 2) +
    W ^ 2 * (g.inner x ((LeviCivita g).toFun B x (B x))
        ((LeviCivita g).toFun B x (B x)) +
      g.inner x ((LeviCivita g).toFun K x (K x))
        ((LeviCivita g).toFun K x (K x)))
  have h₁ := (heB.add heK).const_mul (A ^ 2)
  have h₂ := (hcB.add hcK).const_mul (W ^ 2)
  simp only [Pi.add_apply] at h₁ h₂
  have hR : Integrable R μ := by
    convert h₁.add h₂ using 1
  have hb (x : M) : g.inner x ((Q - V) x) ((Q - V) x) ≤ R x :=
    metric_energy_pairedHessianCorrection_sub_model_le g m w B K s t x (hw x) (hB x) (hK x)
  have hi : Integrable (fun x => g.inner x ((Q - V) x) ((Q - V) x)) μ := by
    apply hR.mono'
      (contMDiff_metric_inner g (Q - V) (Q - V)).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x ((Q - V) x))]
        using hb x
  refine ⟨hi, (integral_mono hi hR hb).trans_eq ?_⟩
  have hadd := integral_add h₁ h₂
  rw [hadd, integral_const_mul, integral_const_mul, integral_add heB heK, integral_add hcB hcK]
end DifferentialGeometry.Geometry.Operator
