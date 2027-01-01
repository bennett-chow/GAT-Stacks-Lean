/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.Rademacher
import RicciFlow.Analysis.Cutoff.SquareRootProfile
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing

/-!
# Initial square-root cutoff regularity and gradient energy

The explicit squared quintic profile has a globally Lipschitz square root. Its
composition with actual Riemannian distance therefore has a genuine classical
gradient almost everywhere, bounded by `15 / (8 * b)`. The weighted energy bound
uses actual Riemannian volume and any nonnegative integrable density. Infinite
ambient volume causes no problem.

The offset can be any real number; set it to zero for the initial pseudolocality
cutoff. These theorems do not assert weak integration by parts or a Sobolev
approximation theorem. Those remain separate consumers of this regularity.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Pseudolocality.Cutoff
open RicciFlow.Analysis.Cutoff RicciFlow.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The square root of the explicit distance cutoff has intrinsic Lipschitz constant
`15 / (8 * b)`, for every real shift. Preconnectedness ensures finite distance. -/
theorem sqrt_quintic_distance_lipschitz
    (g : SmoothRiemannianMetric I M) (O : M) {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∀ x y : M, edist
      (Real.sqrt (quinticProfile (((riemannianEDistOf g O x).toReal + a) / b)))
      (Real.sqrt (quinticProfile (((riemannianEDistOf g O y).toReal + a) / b))) ≤
        (((15 / 8 : ℝ≥0) / b.toNNReal : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
  have hs : LipschitzWith b.toNNReal⁻¹ (fun s : ℝ => (s + a) / b) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ hb.le]
    rw [← sub_div, show x + a - (y + a) = x - y by ring, abs_div, abs_of_pos hb]
    exact le_of_eq (by ring)
  have hc : LipschitzWith ((15 / 8 : ℝ≥0) / b.toNNReal)
      (fun s : ℝ => Real.sqrt (quinticProfile ((s + a) / b))) := by
    have hh := quinticProfile_sqrt_lipschitz.comp hs
    change LipschitzWith ((15 / 8 : ℝ≥0) * b.toNNReal⁻¹)
      (fun s : ℝ => Real.sqrt (quinticProfile ((s + a) / b))) at hh
    simpa only [div_eq_mul_inv] using hh
  intro x y
  exact (hc _ _).trans (mul_le_mul_right
    (DifferentialGeometry.Geometry.Metric.riemannianDistance_toReal_lipschitz g O x y) _)

/-- The square-root cutoff is genuinely differentiable almost everywhere, and its
classical gradient satisfies the sharp profile bound `4 * |grad eta|^2 <= 225 / (16 * b^2)`. -/
theorem ae_sqrt_quintic_distance_gradient_bound
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (O : M) {b : ℝ} (hb : 0 < b) (a : ℝ) :
    let η : M → ℝ := fun x =>
      Real.sqrt (quinticProfile (((riemannianEDistOf g O x).toReal + a) / b))
    ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      MDifferentiableAt I 𝓘(ℝ, ℝ) η x ∧
      4 * g.inner x (gradientFun g η x) (gradientFun g η x) ≤ 225 / (16 * b ^ 2) := by
  let η : M → ℝ := fun x =>
    Real.sqrt (quinticProfile (((riemannianEDistOf g O x).toReal + a) / b))
  let L : ℝ≥0 := (15 / 8) / b.toNNReal
  have hL : (L : ℝ) = 15 / (8 * b) := by
    dsimp only [L]
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat,
      Real.coe_toNNReal _ hb.le]
    ring
  have hlip : ∀ x y, edist (η x) (η y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y :=
    sqrt_quintic_distance_lipschitz g O hb a
  have hd := ae_mdifferentiableAt_of_distance_bound g hlip
  filter_upwards [hd] with x hx
  refine ⟨hx, ?_⟩
  have hn := grad_norm_le_lip_all g hlip (x := x)
  have hnonneg := metric_inner_self_nonneg g x (gradientFun g η x)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) L.coe_nonneg).mpr hn
  change Real.sqrt (g.inner x (gradientFun g η x) (gradientFun g η x)) ^ 2 ≤
    (L : ℝ) ^ 2 at hsq
  rw [Real.sq_sqrt hnonneg] at hsq
  calc
    4 * g.inner x (gradientFun g η x) (gradientFun g η x) ≤ 4 * (L : ℝ) ^ 2 := by
      linarith only [hsq]
    _ = 225 / (16 * b ^ 2) := by rw [hL]; ring

/-- The initial square-root cutoff gradient energy is integrable against every nonnegative
integrable density, and is bounded by `225 / (16 * b^2)` times the density mass. -/
theorem integral_sqrt_quintic_distance_gradient_le
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (O : M) {b : ℝ} (hb : 0 < b) (a : ℝ)
    {u : M → ℝ} (hu : Integrable u (riemannianVolumeMeasure (I := I) (M := M) g))
    (hu0 : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, 0 ≤ u x) :
    let η : M → ℝ := fun x =>
      Real.sqrt (quinticProfile (((riemannianEDistOf g O x).toReal + a) / b))
    Integrable (fun x => 4 * u x * g.inner x (gradientFun g η x) (gradientFun g η x))
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, 4 * u x * g.inner x (gradientFun g η x) (gradientFun g η x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (225 / (16 * b ^ 2)) * ∫ x, u x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let η : M → ℝ := fun x =>
    Real.sqrt (quinticProfile (((riemannianEDistOf g O x).toReal + a) / b))
  let F : M → ℝ := fun x => 4 * u x * g.inner x (gradientFun g η x) (gradientFun g η x)
  let G := 225 / (16 * b ^ 2)
  have hg := ae_sqrt_quintic_distance_gradient_bound g O hb a
  have hF0 : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, 0 ≤ F x := by
    filter_upwards [hu0] with x hx
    exact mul_nonneg (mul_nonneg (by norm_num) hx) (metric_inner_self_nonneg g x _)
  have hFG : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, F x ≤ G * u x := by
    filter_upwards [hu0, hg] with x hx hxg
    have h := mul_le_mul_of_nonneg_left hxg.2 hx
    dsimp only [F, G]
    nlinarith only [h]
  have hFm : AEStronglyMeasurable F (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (hu.aestronglyMeasurable.const_mul 4).mul
      (measurable_inner_gradientFun g η η).aestronglyMeasurable
  have hi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (hu.const_mul G).mono' hFm (by
      filter_upwards [hF0, hFG] with x hx hxG
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hxG)
  refine ⟨hi, ?_⟩
  have h := integral_mono_ae hi (hu.const_mul G) hFG
  simpa only [integral_const_mul] using h

end RicciFlow.Pseudolocality.Cutoff
