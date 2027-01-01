/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianFlux
import RicciFlow.Geometry.Measure.CapacityDivergenceL2

/-!
# First-order transfer for a summed Hessian contraction

The two rank-one fluxes are added before integration. Only their summed
Hessian contraction and actual first-order correction need be integrable;
separate integrability of the two Hessian components is never assumed.
The measure, flux and correction are fixed by explicit formulas.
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
/-- Capacity integration requires only the summed Hessian contraction to be integrable. -/
theorem integral_pairedHessian_eq_neg_firstOrder_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (w φ : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    let F := (1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)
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
    Integrable (fun x => g.inner x (F x) (F x)) ν →
    Integrable (fun x => w x / 2 *
      (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x))) ν →
    Integrable (fun x => mvfderiv I φ x (Q x)) ν →
    (∫ x, w x / 2 * (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) ∂ν) =
      -(∫ x, mvfderiv I φ x (Q x) ∂ν) := by
  dsimp only
  intro hlim he he0 hF hC hQ
  let F := (1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)
  have hid := fun x => weightedDivergence_pairedHessianFlux g m w φ B K x
  have hdiv : Integrable (weightedDivergence g m F)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) := by
    exact (hC.add hQ).congr (Filter.Eventually.of_forall fun x => (hid x).symm)
  have hz := integral_weightedDivergence_eq_zero_of_capacity_l2 g hm hmpos
    F χ hχc hχ0 hχ1 hlim he he0 hF hdiv
  change (∫ x, weightedDivergence g m
    ((1 / 2 : ℝ) • (rankOneHessianFlux w φ B + rankOneHessianFlux w φ K)) x
    ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) = 0 at hz
  simp_rw [hid] at hz
  rw [integral_add hC hQ] at hz
  linarith
end DifferentialGeometry.Integral.Measure

