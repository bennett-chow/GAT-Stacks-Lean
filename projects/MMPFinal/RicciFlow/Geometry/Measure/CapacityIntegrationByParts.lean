/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.WeightedDivergenceIntegral
import RicciFlow.Geometry.Measure.CutoffTransport

/-!
# Weighted integration by parts from capacity cutoffs

Smooth cutoffs of compact support, converging to one almost everywhere
and with Dirichlet energy tending to zero, suffice for integration by
parts for bounded fields with integrable divergence. A bounded smooth
test additionally needs its directional derivative in L1. The score
corollary retains the actual derivative and actual weighted divergence.
Existence of the cutoffs on a singular-flow source is a separate input.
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

/-- Capacity cutoffs remove the boundary contribution of a bounded field. -/
theorem integral_weightedDivergence_eq_zero_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    (∫ x, weightedDivergence g m v x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) = 0 := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hconv := tendsto_integral_abs_weightedDivergence_cutoff_sub
    g m χ v μ hχ0 hχ1 hlim he he0 hC hv hdiv
  have hc := fun j => integral_weightedDivergence_eq_zero_of_hasCompactSupport g hm hmpos
    (multiplySmoothVectorField (χ j) v)
    (isCompact_tsupport_multiplySmoothVectorField (χ j) (hχc j) v)
  have hb (j : ℕ) : |∫ x, weightedDivergence g m v x ∂μ| ≤
      ∫ x, |weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x| ∂μ := by
    have hn := norm_integral_le_integral_norm (μ := μ)
      (fun x => weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x)
    rw [integral_sub (hc j).1 hdiv, (hc j).2, zero_sub] at hn
    simpa only [Real.norm_eq_abs, abs_neg] using hn
  exact abs_nonpos_iff.mp (ge_of_tendsto hconv.2 (Filter.Eventually.of_forall hb))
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


/-- Weighted integration by parts for bounded smooth tests under capacity cutoffs. -/
theorem integral_directionalDerivative_eq_neg_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (φ : C^∞⟮I, M; ℝ⟯) {W : ℝ} (hW : 0 ≤ W) (hφW : ∀ x, |φ x| ≤ W)
    (hdφ : Integrable (fun x => mvfderiv I φ x (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    (∫ x, mvfderiv I φ x (v x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) =
    -(∫ x, φ x * weightedDivergence g m v x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hp : Integrable (fun x => φ x * weightedDivergence g m v x) μ :=
    hdiv.bdd_mul φ.contMDiff.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hφW x)
  have hfield (x : M) :
      g.inner x (multiplySmoothVectorField φ v x) (multiplySmoothVectorField φ v x) ≤
        (W * C) ^ 2 := by
    rw [metric_energy_multiplySmoothVectorField]
    have hs : (φ x) ^ 2 ≤ W ^ 2 := by
      nlinarith [sq_abs (φ x), sq_nonneg (W - |φ x|), hφW x, abs_nonneg (φ x)]
    calc
      (φ x) ^ 2 * g.inner x (v x) (v x) ≤ W ^ 2 * C ^ 2 :=
        mul_le_mul hs (hv x) (metric_inner_self_nonneg g x (v x)) (sq_nonneg W)
      _ = (W * C) ^ 2 := by ring
  have hid (x : M) := weightedDivergence_multiplySmoothVectorField g m φ v x
  have hfdiv : Integrable (weightedDivergence g m (multiplySmoothVectorField φ v)) μ := by
    exact (hp.add hdφ).congr (Filter.Eventually.of_forall fun x => (hid x).symm)
  have hz := integral_weightedDivergence_eq_zero_of_capacity g hm hmpos
    (multiplySmoothVectorField φ v) χ hχc hχ0 hχ1 hlim he he0 (mul_nonneg hW hC)
    hfield hfdiv
  simp_rw [hid] at hz
  rw [integral_add hp hdφ] at hz
  linarith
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



/-- The scalar Stein defect is controlled by the actual weighted score error. -/
theorem integral_stein_defect_le_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (φ : C^∞⟮I, M; ℝ⟯) {W : ℝ} (hW : 0 ≤ W) (hφW : ∀ x, |φ x| ≤ W)
    (hdφ : Integrable (fun x => mvfderiv I φ x (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    {X : M → ℝ} (hX : Integrable X
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    |∫ x, mvfderiv I φ x (v x) - X x / 2 * φ x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))| ≤
      W * ∫ x, |weightedDivergence g m v x + X x / 2|
        ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)) := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hφmeas := φ.contMDiff.continuous.measurable.aestronglyMeasurable (μ := μ)
  have hφnorm : ∀ᵐ x ∂μ, ‖φ x‖ ≤ W :=
    Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hφW x
  have heScore : Integrable (fun x => weightedDivergence g m v x + X x / 2) μ :=
    hdiv.add (hX.div_const 2)
  have heabs : Integrable (fun x => |weightedDivergence g m v x + X x / 2|) μ := by
    simpa only [Real.norm_eq_abs] using heScore.norm
  have hep := heScore.bdd_mul hφmeas hφnorm
  have hxp := (hX.div_const 2).mul_bdd hφmeas hφnorm
  have hdp := hdiv.bdd_mul hφmeas hφnorm
  have hg := integral_directionalDerivative_eq_neg_of_capacity
    g hm hmpos v χ hχc hχ0 hχ1 hlim he he0 hC hv hdiv φ hW hφW hdφ
  have hid : (∫ x, mvfderiv I φ x (v x) - X x / 2 * φ x ∂μ) =
      -(∫ x, φ x * (weightedDivergence g m v x + X x / 2) ∂μ) := by
    rw [integral_sub hdφ hxp, hg]
    have hp : (fun x => φ x * (weightedDivergence g m v x + X x / 2)) =
        (fun x => φ x * weightedDivergence g m v x + X x / 2 * φ x) := by
      funext x
      ring
    rw [hp, integral_add hdp hxp]
    ring
  rw [hid, abs_neg]
  calc
    |∫ x, φ x * (weightedDivergence g m v x + X x / 2) ∂μ| ≤
        ∫ x, |φ x * (weightedDivergence g m v x + X x / 2)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ) (fun x => φ x * (weightedDivergence g m v x + X x / 2))
    _ ≤ ∫ x, W * |weightedDivergence g m v x + X x / 2| ∂μ := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hep.norm)
        (heabs.const_mul W)
      intro x
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hφW x) (abs_nonneg _)
    _ = W * ∫ x, |weightedDivergence g m v x + X x / 2| ∂μ := integral_const_mul _ _
end DifferentialGeometry.Integral.Measure
