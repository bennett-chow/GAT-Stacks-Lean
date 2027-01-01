/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.PositiveTensorTrace
import RicciFlow.Geometry.Measure.HessianFluxEnergyIntegral
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-!
# First-order terminal-tensor transfer from positive trace

The actual tensor relation, integrable positive trace and Ricci contraction
produce integrability of the summed Hessian contraction. Capacity integration
then gives the actual metric-minus-Ricci-plus-first-order formula. No separate
integrability of the real Hessian components is imposed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- The actual tensor relation and positive trace produce integrability of the paired Hessian. -/
theorem integrable_pairedHessian_of_positive_trace
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (S : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hS : ∀ x, (S x).IsPosSemidef)
    (hSB : AEStronglyMeasurable (fun x => S x (B x) (B x)) μ)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hidentity : ∀ x, S x (B x) (B x) =
      g.inner x (B x) (B x) - 2 * metricRicciAt g x (fun _ : Fin 2 => B x) -
        (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) / 2)
    (htr : Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData g x).metric.sharp.toLinearMap.comp (S x))) μ)
    (he : Integrable (fun x => g.inner x (B x) (B x)) μ)
    (hRic : Integrable (fun x => metricRicciAt g x (fun _ : Fin 2 => B x)) μ) :
    Integrable (fun x => w x / 2 *
      (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x))) μ := by
  have hwm := w.contMDiff.continuous.measurable.aestronglyMeasurable (μ := μ)
  have hwb : ∀ᵐ x ∂μ, ‖w x‖ ≤ W :=
    Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hw x
  have hterm := (integrable_weighted_positive_bilinear_of_trace g μ S hS B w
    hSB hwm hw hB htr).1
  have hmetric := he.bdd_mul hwm hwb
  have hric := hRic.bdd_mul hwm hwb
  apply ((hmetric.sub (hric.const_mul 2)).sub hterm).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]
    rw [hidentity x]
    ring
end DifferentialGeometry.Integral.Measure


noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
/-- The positive tensor relation transfers to metric, Ricci and first-order integrals. -/
theorem integral_positive_tensor_eq_metric_sub_ricci_add_firstOrder
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (S : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hS : ∀ x, (S x).IsPosSemidef)
    (hidentity : ∀ x, S x (B x) (B x) =
      g.inner x (B x) (B x) - 2 * metricRicciAt g x (fun _ : Fin 2 => B x) -
        (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) / 2)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    let Q : (x : M) → TangentSpace I x := fun x =>
      (1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x))))
    (∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
    (∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) ν) →
    Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂ν) atTop (𝓝 0) →
    AEStronglyMeasurable (fun x => S x (B x) (B x)) ν →
    Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData g x).metric.sharp.toLinearMap.comp (S x))) ν →
    Integrable (fun x => g.inner x (B x) (B x)) ν →
    Integrable (fun x => metricRicciAt g x (fun _ : Fin 2 => B x)) ν →
    Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) ν →
    Integrable (fun x => g.inner x (Q x) (Q x)) ν →
    (∫ x, w x * S x (B x) (B x) ∂ν) =
      (∫ x, w x * g.inner x (B x) (B x) ∂ν) -
        2 * (∫ x, w x * metricRicciAt g x (fun _ : Fin 2 => B x) ∂ν) +
        (∫ x, mvfderiv I φ x (Q x) ∂ν) := by
  dsimp only
  intro hlim heχ heχ0 hSB htr he hRic hφ hQ
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hC := integrable_pairedHessian_of_positive_trace g ν w φ B K S hS hSB
    hw hB hidentity htr he hRic
  have htransfer := integral_pairedHessian_eq_neg_firstOrder_of_energy_bounds g hm hmpos
    w φ B K hw hB hK χ hχc hχ0 hχ1 hlim heχ heχ0 hφ hC hQ
  have hwm := w.contMDiff.continuous.measurable.aestronglyMeasurable (μ := ν)
  have hwb : ∀ᵐ x ∂ν, ‖w x‖ ≤ W :=
    Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hw x
  have hmtr := he.bdd_mul hwm hwb
  have hric := hRic.bdd_mul hwm hwb
  calc
    _ = ∫ x, (w x * g.inner x (B x) (B x) -
        2 * (w x * metricRicciAt g x (fun _ : Fin 2 => B x))) -
        w x / 2 * (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [hidentity x]
        ring
    _ = _ := by
      have hd := integral_sub (hmtr.sub (hric.const_mul 2)) hC
      simp only [Pi.sub_apply] at hd
      rw [hd, integral_sub hmtr (hric.const_mul 2), integral_const_mul,
        htransfer, sub_neg_eq_add]
end DifferentialGeometry.Integral.Measure

