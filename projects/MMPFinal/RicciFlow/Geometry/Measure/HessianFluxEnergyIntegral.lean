/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.HessianFluxIntegral
import RicciFlow.Geometry.Measure.HessianFluxEnergy
import RicciFlow.Geometry.Measure.HessianCorrectionEnergy

/-!
# Paired Hessian transfer from energy bounds

Bounded coefficients and directions, finite gradient and correction energies,
and capacity cutoffs produce the first-order transfer identity. Integrability
of the summed Hessian contraction remains an explicit input.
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


open DifferentialGeometry.Geometry.Connection
/-- Bounded directions and finite gradient/correction energies give paired Hessian transfer. -/
theorem integral_pairedHessian_eq_neg_firstOrder_of_energy_bounds
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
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
    Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) ν →
    Integrable (fun x => w x / 2 *
      (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x))) ν →
    Integrable (fun x => g.inner x (Q x) (Q x)) ν →
    (∫ x, w x / 2 * (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) ∂ν) =
      -(∫ x, mvfderiv I φ x (Q x) ∂ν) := by
  dsimp only
  intro hlim he he0 hφ hC hQ
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hF := (integrable_pairedHessianFlux_energy g w φ B K ν hw hB hK hφ).1
  have hr := (integrable_pairedHessianCorrection_of_energy g hm
    (fun x => ne_of_gt (hmpos x)) w φ B K ν hφ hC hQ).1
  exact integral_pairedHessian_eq_neg_firstOrder_of_capacity g hm hmpos w φ B K
    χ hχc hχ0 hχ1 hlim he he0 hF hC hr
end DifferentialGeometry.Integral.Measure


