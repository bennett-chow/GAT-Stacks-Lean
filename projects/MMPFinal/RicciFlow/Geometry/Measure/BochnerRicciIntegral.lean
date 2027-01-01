/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.BochnerRicciFlux
import RicciFlow.Geometry.Measure.CapacityDivergenceL2

/-!
# Integrated gradient Ricci contraction

The actual Bochner flux is integrated against positive smooth weighted
Riemannian volume using vanishing-energy capacity cutoffs. The theorem
requires finite flux energy and integrability of each displayed term;
it supplies no selected-clock KRF estimates by itself.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Capacity cutoffs integrate the actual scalar Bochner Ricci identity without a boundary term. -/
theorem integral_gradientRicci_eq_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (w X : C^∞⟮I, M; ℝ⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    let F := bochnerRicciFlux g w X
    (∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
    (∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) ν) →
    Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂ν) atTop (𝓝 0) →
    Integrable (fun x => g.inner x (F x) (F x)) ν →
    Integrable (fun x => w x * normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) ν →
    Integrable (fun x => w x * metricRicciAt g x
      (fun _ : Fin 2 => gradientFun g X x)) ν →
    Integrable (fun x => w x * (ΔG g X x) ^ 2) ν →
    Integrable (fun x => mvfderiv I w x (gradientFun g (normGradSqFun g X) x)) ν →
    Integrable (fun x => ΔG g X x * mvfderiv I w x (gradientFun g X x)) ν →
    Integrable (fun x => mvfderiv I m x (F x) / m x) ν →
    (∫ x, w x * metricRicciAt g x (fun _ : Fin 2 => gradientFun g X x) ∂ν) =
      (∫ x, w x * (ΔG g X x) ^ 2 ∂ν) -
      (∫ x, w x * normSq0S g x 2
        (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂ν) -
      (1 / 2 : ℝ) * (∫ x, mvfderiv I w x (gradientFun g (normGradSqFun g X) x) ∂ν) +
      (∫ x, ΔG g X x * mvfderiv I w x (gradientFun g X x) ∂ν) -
      (∫ x, mvfderiv I m x (F x) / m x ∂ν) := by
  dsimp only
  intro hlim he he0 hF hH hR hL hP hQ hZ
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let F := bochnerRicciFlux g w X
  have hid := fun x => weightedDivergence_bochnerRicciFlux g m w X x
  have hdiv : Integrable (weightedDivergence g m F) ν :=
    (((((hH.add hR).sub hL).add (hP.const_mul (1 / 2 : ℝ))).sub hQ).add hZ).congr
      (Filter.Eventually.of_forall fun x => (hid x).symm)
  have hz := integral_weightedDivergence_eq_zero_of_capacity_l2 g hm hmpos
    F χ hχc hχ0 hχ1 hlim he he0 hF hdiv
  change (∫ x, weightedDivergence g m (bochnerRicciFlux g w X) x ∂ν) = 0 at hz
  simp_rw [hid] at hz
  have h1 := integral_add
    ((((hH.add hR).sub hL).add (hP.const_mul (1 / 2 : ℝ))).sub hQ) hZ
  have h2 := integral_sub (((hH.add hR).sub hL).add (hP.const_mul (1 / 2 : ℝ))) hQ
  have h3 := integral_add ((hH.add hR).sub hL) (hP.const_mul (1 / 2 : ℝ))
  have h4 := integral_sub (hH.add hR) hL
  have h5 := integral_add hH hR
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, integral_const_mul] at hz
  linarith
end DifferentialGeometry.Integral.Measure

