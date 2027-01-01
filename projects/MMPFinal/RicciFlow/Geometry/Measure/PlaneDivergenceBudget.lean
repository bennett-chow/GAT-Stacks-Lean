/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PlaneDivergenceError
import RicciFlow.Analysis.Integration.CoefficientEnergy

/-!
# Actual plane divergence error budgets

Bounded smooth plane coefficients and their first partial derivatives
give L1 and squared-integral bounds from the actual coordinate and score
errors. The Borel measure need not be finite or equal a weighted volume.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
private theorem continuous_plane_partials {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    Continuous (fun z : ℝ × ℝ => deriv (fun u => F (u, z.2)) z.1) ∧
      Continuous (fun z : ℝ × ℝ => deriv (fun u => F (z.1, u)) z.2) := by
  constructor
  · have h := (hF.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((1, 0) : ℝ × ℝ)))
    convert h using 1
    funext z
    symm
    simpa using PlaneCalculus.fderiv_plane_apply
      (hF.differentiable (by simp) z) (1, 0)
  · have h := (hF.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((0, 1) : ℝ × ℝ)))
    convert h using 1
    funext z
    symm
    simpa using PlaneCalculus.fderiv_plane_apply
      (hF.differentiable (by simp) z) (0, 1)

/-- Three actual L1 calibration errors bound the divergence error of a smooth plane coefficient. -/
theorem integrable_plane_divergence_error_and_integral_abs_le
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b : ℝ) (μ : Measure M)
    {C : ℝ} (hbound : ∀ x,
      |deriv (fun u => F (u, Y x)) (X x)| ≤ C ∧
      |deriv (fun u => F (X x, u)) (Y x)| ≤ C ∧ |F (X x, Y x)| ≤ C)
    (he₁ : Integrable (fun x => mvfderiv I X x (V x) - a) μ)
    (he₂ : Integrable (fun x => mvfderiv I Y x (V x) - b) μ)
    (he₃ : Integrable
      (fun x => weightedDivergence g m V x + (a * X x + b * Y x) / 2) μ) :
    let R := fun x => weightedDivergence g m (fun y => F (X y, Y y) • V y) x -
      (a * deriv (fun u => F (u, Y x)) (X x) +
        b * deriv (fun u => F (X x, u)) (Y x) -
        (a * X x + b * Y x) / 2 * F (X x, Y x))
    Integrable R μ ∧ (∫ x, |R x| ∂μ) ≤
      C * ((∫ x, |mvfderiv I X x (V x) - a| ∂μ) +
        (∫ x, |mvfderiv I Y x (V x) - b| ∂μ) +
        ∫ x, |weightedDivergence g m V x + (a * X x + b * Y x) / 2| ∂μ) := by
  have hc := hX.continuous.prodMk hY.continuous
  have hd := continuous_plane_partials hF
  have hi := integrable_three_terms_and_integral_abs_le
    (hd.1.comp hc).measurable.aestronglyMeasurable
    (hd.2.comp hc).measurable.aestronglyMeasurable
    (hF.continuous.comp hc).measurable.aestronglyMeasurable
    he₁ he₂ he₃
    (Filter.Eventually.of_forall fun x => (hbound x).1)
    (Filter.Eventually.of_forall fun x => (hbound x).2.1)
    (Filter.Eventually.of_forall fun x => (hbound x).2.2)
  dsimp only
  simp_rw [weightedDivergence_plane_comp_error g m V hX hY hF a b]
  exact hi
/-- Three L2 calibration errors bound the squared divergence defect of a plane coefficient. -/
theorem integrable_plane_divergence_error_sq_and_integral_le
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b : ℝ) (μ : Measure M)
    {C : ℝ} (hbound : ∀ x,
      |deriv (fun u => F (u, Y x)) (X x)| ≤ C ∧
      |deriv (fun u => F (X x, u)) (Y x)| ≤ C ∧ |F (X x, Y x)| ≤ C)
    (he₁ : MemLp (fun x => mvfderiv I X x (V x) - a) 2 μ)
    (he₂ : MemLp (fun x => mvfderiv I Y x (V x) - b) 2 μ)
    (he₃ : MemLp
      (fun x => weightedDivergence g m V x + (a * X x + b * Y x) / 2) 2 μ) :
    let R := fun x => weightedDivergence g m (fun y => F (X y, Y y) • V y) x -
      (a * deriv (fun u => F (u, Y x)) (X x) +
        b * deriv (fun u => F (X x, u)) (Y x) -
        (a * X x + b * Y x) / 2 * F (X x, Y x))
    Integrable (fun x => R x ^ 2) μ ∧ (∫ x, R x ^ 2 ∂μ) ≤
      3 * C ^ 2 * ((∫ x, (mvfderiv I X x (V x) - a) ^ 2 ∂μ) +
        (∫ x, (mvfderiv I Y x (V x) - b) ^ 2 ∂μ) +
        ∫ x, (weightedDivergence g m V x + (a * X x + b * Y x) / 2) ^ 2 ∂μ) := by
  have hc := hX.continuous.prodMk hY.continuous
  have hd := continuous_plane_partials hF
  have hi := integrable_three_terms_sq_and_integral_le
    (hd.1.comp hc).measurable.aestronglyMeasurable
    (hd.2.comp hc).measurable.aestronglyMeasurable
    (hF.continuous.comp hc).measurable.aestronglyMeasurable
    he₁ he₂ he₃
    (Filter.Eventually.of_forall fun x => (hbound x).1)
    (Filter.Eventually.of_forall fun x => (hbound x).2.1)
    (Filter.Eventually.of_forall fun x => (hbound x).2.2)
  dsimp only
  simp_rw [weightedDivergence_plane_comp_error g m V hX hY hF a b]
  exact hi
end DifferentialGeometry.Geometry.Operator
