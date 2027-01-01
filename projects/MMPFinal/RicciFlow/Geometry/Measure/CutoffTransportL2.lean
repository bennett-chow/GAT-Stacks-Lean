/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffEnergy
import RicciFlow.Analysis.Integration.ProductEnergy

/-!
# Capacity boundary terms for square-integrable fields

Finite metric field energy suffices for L1 control of directional cutoff
errors and preservation of integrable weighted divergence. No boundedness
of the field and no finite-volume hypothesis are required.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Finite gradient and field energies control the actual directional derivative in L1. -/
theorem integral_abs_directionalDerivative_le_sqrt_energies
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    (hf : Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) μ)
    (hv : Integrable (fun x => g.inner x (v x) (v x)) μ) :
    Integrable (fun x => mvfderiv I f x (v x)) μ ∧
      (∫ x, |mvfderiv I f x (v x)| ∂μ) ≤
        Real.sqrt (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) *
          Real.sqrt (∫ x, g.inner x (v x) (v x) ∂μ) := by
  apply integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    (contMDiff_directionalDerivative f.contMDiff v).continuous.measurable.aestronglyMeasurable
    hf hv
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
  exact Filter.Eventually.of_forall fun x => by
    rw [← inner_gradientFun g f x (v x)]
    exact g.metric_inner_cauchy_schwarz_sq x _ _

/-- Vanishing cutoff energy removes the boundary term of a square-integrable field. -/
theorem tendsto_integral_abs_directionalDerivative_of_l2_energy
    (g : SmoothRiemannianMetric I M) (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ) atTop (𝓝 0))
    (hv : Integrable (fun x => g.inner x (v x) (v x)) μ) :
    Tendsto (fun j => ∫ x, |mvfderiv I (χ j) x (v x)| ∂μ) atTop (𝓝 0) := by
  have hl := (Real.continuous_sqrt.continuousAt.tendsto.comp he0).mul_const
    (Real.sqrt (∫ x, g.inner x (v x) (v x) ∂μ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hl)
  · intro j
    exact integral_nonneg (fun x => abs_nonneg _)
  · intro j
    exact (integral_abs_directionalDerivative_le_sqrt_energies g (χ j) v μ (he j) hv).2

/-- Capacity cutoffs preserve the integrable divergence of an L2 field in L1. -/
theorem tendsto_integral_abs_weightedDivergence_cutoff_sub_of_l2
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ) atTop (𝓝 0))
    (hv : Integrable (fun x => g.inner x (v x) (v x)) μ)
    (hdiv : Integrable (weightedDivergence g m v) μ) :
    (∀ j, Integrable
      (fun x => weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x) μ) ∧
    Tendsto (fun j => ∫ x,
      |weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x| ∂μ) atTop (𝓝 0) := by
  have hd := fun j =>
    (integral_abs_directionalDerivative_le_sqrt_energies g (χ j) v μ (he j) hv).1
  have hd0 := tendsto_integral_abs_directionalDerivative_of_l2_energy g χ v μ he he0 hv
  have ha := tendsto_integral_abs_affine_cutoff_error hdiv
    (aestronglyMeasurable_const (b := (1 : ℝ)))
    (Filter.Eventually.of_forall fun _ => (show |(1 : ℝ)| ≤ 1 by norm_num))
    (fun j => (χ j).contMDiff.continuous.measurable) hχ0 hχ1 hlim hd hd0
  have hid : ∀ j x,
      weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x =
      (χ j x - 1) * weightedDivergence g m v x +
        1 * mvfderiv I (χ j) x (v x) := by
    intro j x
    rw [weightedDivergence_multiplySmoothVectorField]
    ring
  simp_rw [hid]
  exact ha
end DifferentialGeometry.Geometry.Operator

