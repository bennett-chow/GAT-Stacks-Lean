/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.PositiveTensorTransfer

/-!
# Terminal-tensor transfer with an integrable first-order pairing

Positive trace supplies the summed Hessian domain. The actual paired
flux has finite energy from the potential gradient and bounded fields.
Only integrability of the resulting potential pairing is required;
finite energy of the whole correction field is unnecessary.
-/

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
/-- Positive trace and an integrable actual pairing suffice for the terminal-tensor identity. -/
theorem integral_positive_tensor_eq_firstOrder_of_integrable_pairing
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
    Integrable (fun x => mvfderiv I φ x (Q x)) ν →
    (∫ x, w x * S x (B x) (B x) ∂ν) =
      (∫ x, w x * g.inner x (B x) (B x) ∂ν) -
        2 * (∫ x, w x * metricRicciAt g x (fun _ : Fin 2 => B x) ∂ν) +
        (∫ x, mvfderiv I φ x (Q x) ∂ν) := by
  dsimp only
  intro hlim heχ heχ0 hSB htr he hRic hφ hQ
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hC := integrable_pairedHessian_of_positive_trace g ν w φ B K S hS hSB
    hw hB hidentity htr he hRic
  have hF := integrable_pairedHessianFlux_energy g w φ B K ν hw hB hK hφ
  have htransfer := integral_pairedHessian_eq_neg_firstOrder_of_capacity g hm hmpos
    w φ B K χ hχc hχ0 hχ1 hlim heχ heχ0 hF.1 hC hQ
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
