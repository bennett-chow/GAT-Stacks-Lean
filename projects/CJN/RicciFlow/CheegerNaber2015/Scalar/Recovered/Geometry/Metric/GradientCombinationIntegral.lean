/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Metric.GradientCombinationSquare

/-! Original squared Gram errors control every actual unit scalar combination. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Entrywise original squared Gram errors give integrability and a uniform
square-error bound for every unit scalar combination. The exact loss is k in
the error tolerance and no pointwise gradient estimate is assumed. -/
theorem integral_gradient_combination_error_sq_le
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) U)
    (μ : Measure M) {δ : ℝ}
    (hi : ∀ i j, IntegrableOn (fun x =>
      (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2) U μ)
    (herror : ∀ i j, (∫ x in U,
      (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2 ∂μ) ≤
      δ ^ 2 * μ.real U)
    (c : Fin k → ℝ) (hc : ∑ i, c i ^ 2 = 1) :
    IntegrableOn (fun x => (normGradSqFun g (fun y => ∑ i, c i * u i y) x - 1) ^ 2) U μ ∧
      (∫ x in U, (normGradSqFun g (fun y => ∑ i, c i * u i y) x - 1) ^ 2 ∂μ) ≤
        ((k : ℝ) * δ) ^ 2 * μ.real U := by
  let f := fun y => ∑ i, c i * u i y
  let G := fun x i j => (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) -
    if i = j then 1 else 0) ^ 2
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U :=
    contMDiffOn_finsetSum fun i _ => contMDiffOn_const.mul (hu i)
  have hfc : ContinuousOn (fun x => (normGradSqFun g f x - 1) ^ 2) U := by
    simpa only [normGradSqFun_def, Pi.pow_apply, Pi.sub_apply] using!
      (((contMDiffOn_inner_gradFun g hU hf hf).continuousOn.sub continuousOn_const).pow 2)
  have hsum : Integrable (fun x => ∑ i, ∑ j, G x i j) (μ.restrict U) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have hbound (x : M) (hx : x ∈ U) : (normGradSqFun g f x - 1) ^ 2 ≤ ∑ i, ∑ j, G x i j :=
    gradient_combination_error_sq_le_entries g u c hc
      (fun i => ((hu i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hae := (ae_restrict_mem (μ := μ) hU.measurableSet).mono fun x hx => hbound x hx
  have hfi : IntegrableOn (fun x => (normGradSqFun g f x - 1) ^ 2) U μ :=
    hsum.mono_nonneg (hfc.aestronglyMeasurable hU.measurableSet)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) hae
  refine ⟨hfi, ?_⟩
  have hh := integral_mono_ae hfi hsum hae
  have heq : (∫ x in U, ∑ i, ∑ j, G x i j ∂μ) = ∑ i, ∑ j, ∫ x in U, G x i j ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  rw [heq] at hh
  refine hh.trans ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => herror i j).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end DifferentialGeometry
