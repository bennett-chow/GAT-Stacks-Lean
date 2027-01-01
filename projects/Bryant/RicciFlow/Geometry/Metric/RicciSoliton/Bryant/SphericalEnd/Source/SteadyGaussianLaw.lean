/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyBlowdownGaussian
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Weak convergence of the centered, rescaled potential increments -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G}

/-- Probability law of the physical increment; centering uses both the
terminal point and its elapsed physical time. -/
def backwardHeightLaw (e : SliceCoordinates M G) (f : M → ℝ) (E scale : ℝ)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : M) : ProbabilityMeasure ℝ :=
  (backwardProbabilityIn e t q s).map (fun y => scale*(f y-f q-E*((t:ℝ)-s)))

variable [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- Lévy's continuity theorem applied to the actual pushed-forward physical
rows, for arbitrary moving poles and physical time pairs. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.tendsto_backwardHeightLaw
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    {scale : ℕ → ℝ} (hn : ∀ᶠ i in atTop, 0 ≤ scale i) (hl : Tendsto scale atTop (𝓝 0))
    (t : ℕ → Iio (0 : ℝ)) (s : ∀ i, Iio (t i : ℝ)) {σ : ℝ}
    (hσ : Tendsto (fun i => (scale i) ^ 2 * ((t i : ℝ) - s i)) atTop (𝓝 σ)) (q : ℕ → M) :
    Tendsto (fun i => backwardHeightLaw e f E (scale i) (t i) (s i) (q i)) atTop
      (𝓝 (⟨gaussianReal 0 (2*E*σ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hσ0 : 0 ≤ σ := ge_of_tendsto hσ (Eventually.of_forall fun i =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (s i).property.le))
  have hE0 : 0 ≤ E := by
    rw [← hE (q 0)]
    exact add_nonneg (S.scalar_nonneg _) (metric_inner_self_nonneg g _ _)
  have hvar : 0 ≤ 2*E*σ := by positivity
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  have hc : charFun (gaussianReal 0 (2*E*σ).toNNReal) θ = (Real.exp (-(θ^2)*E*σ) : ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ hvar]
    push_cast
    ring
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 (2*E*σ).toNNReal) θ))
  rw [hc]
  convert S.tendsto_gaussian_height_increment he hE hn hl t s hσ q θ using 1
  funext i
  let h := fun y : M => scale i * (f y - f (q i) - E*((t i : ℝ) - s i))
  have hm : Measurable h :=
    measurable_const.mul ((f.contMDiff.continuous.measurable.sub_const _).sub_const _)
  let μ := (backwardProbabilityIn e (t i) (q i) (s i) : Measure M)
  change charFun (μ.map h) θ = _
  rw [charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)]
  congr 1
  funext y
  dsimp only [h]
  push_cast
  congr 1
  ring

end BryantBlueprint.SphericalEnd
