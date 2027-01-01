/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Definitions
import RicciFlow.CheegerJiangNaber.Heat.LogDensity

/-! Exact covariance under a constant change of reference measure.
This is the normalization bridge for source 4.15, not a convergence theorem. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reference volume divided by the positive normalization constant c.
For source 4.15, c is the actual volume of the unit ball at the basepoint. -/
def renormalizedRiemannianVolume (g : SmoothRiemannianMetric I M) (c : ℝ) : Measure M :=
  ENNReal.ofReal c⁻¹ • riemannianVolumeMeasure I M g

/-- Density against the divided reference measure. It is not a heat kernel
normalized against the original unscaled volume. -/
def PositiveHeatKernel.renormalizedDensity (K : PositiveHeatKernel g) (c : ℝ)
    (t : ℝ) (x y : M) : ℝ := c * K.density t x y

/-- Reference scaling and density scaling cancel exactly, at every time. -/
theorem PositiveHeatKernel.renormalized_kernelMeasure (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (t : ℝ) (x : M) :
    (renormalizedRiemannianVolume g c).withDensity
      (fun y => ENNReal.ofReal (K.renormalizedDensity c t x y)) =
        kernelMeasure g K.density t x := by
  unfold renormalizedRiemannianVolume renormalizedDensity kernelMeasure
  simp_rw [ENNReal.ofReal_mul hc.le]
  rw [withDensity_smul_measure]
  change ENNReal.ofReal c⁻¹ •
    (riemannianVolumeMeasure I M g).withDensity
      (ENNReal.ofReal c • (fun y => ENNReal.ofReal (K.density t x y))) = _
  rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul,
    ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_smul]

/-- The renormalized density still integrates to one against its own reference. -/
theorem PositiveHeatKernel.renormalized_mass_one (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) (x : M) :
    (∫⁻ y, ENNReal.ofReal (K.renormalizedDensity c t x y)
      ∂renormalizedRiemannianVolume g c) = 1 := by
  have hm := congrArg (fun μ : Measure M => μ univ) (K.renormalized_kernelMeasure hc t x)
  simpa only [withDensity_apply _ MeasurableSet.univ, kernelMeasure, Measure.restrict_univ,
    K.mass_one t ht x] using hm

/-- Initial-value convergence is unchanged because the distributions are identical. -/
theorem PositiveHeatKernel.renormalized_initial (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (x : M) (φ : M → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y ∂(renormalizedRiemannianVolume g c).withDensity
      (fun z => ENNReal.ofReal (K.renormalizedDensity c t x z)))
      (𝓝[>] 0) (𝓝 (φ x)) := by
  simpa only [K.renormalized_kernelMeasure hc] using K.initial x φ hφ hcompact

/-- The convolution remains integrable with the divided reference measure. -/
theorem PositiveHeatKernel.renormalized_semigroup_integrable (K : PositiveHeatKernel g)
    (c : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : M) :
    Integrable (fun z => K.renormalizedDensity c s x z * K.renormalizedDensity c t z y)
      (renormalizedRiemannianVolume g c) := by
  have h := ((K.semigroup_integrable s hs t ht x y).const_mul (c ^ 2)).smul_measure
    (c := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top
  unfold renormalizedRiemannianVolume
  apply h.congr
  exact Eventually.of_forall (fun z => by unfold renormalizedDensity; ring)

/-- The heat semigroup identity uses the scaled density on both factors and
its corresponding divided reference measure. -/
theorem PositiveHeatKernel.renormalized_semigroup (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : M) :
    K.renormalizedDensity c (s + t) x y =
      ∫ z, K.renormalizedDensity c s x z * K.renormalizedDensity c t z y
        ∂renormalizedRiemannianVolume g c := by
  unfold renormalizedDensity renormalizedRiemannianVolume
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hc).le]
  have he : (fun z => c * K.density s x z * (c * K.density t z y)) =
      (fun z => c ^ 2 * (K.density s x z * K.density t z y)) := by
    ext z
    ring
  rw [he, integral_const_mul, ← K.semigroup s hs t ht x y]
  change c * K.density (s + t) x y = c⁻¹ * (c ^ 2 * K.density (s + t) x y)
  field_simp

/-- Multiplication by the reference normalization preserves the heat equation. -/
theorem PositiveHeatKernel.renormalized_heat_equation (K : PositiveHeatKernel g)
    (c : ℝ) {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => K.renormalizedDensity c s x y)
      (laplacian (LeviCivita g) g (K.renormalizedDensity c t x) y) t := by
  have hmd := (K.spatial_smooth t ht x).mdifferentiable (by simp)
  have hgrad : MDiffAt (T% fun z => gradientFun g (K.density t x) z) y :=
    (gradientFun_contMDiffAt g (K.spatial_smooth t ht x y)).mdifferentiableAt (by simp)
  have he : K.renormalizedDensity c t x = c • K.density t x := rfl
  rw [he, laplacian_const_smul (LeviCivita g) g c hmd hgrad]
  exact (K.heat_equation t ht x y).const_mul c

/-- The logarithmic heat density changes by minus log c; using the same
logarithmic potential for the two reference measures would be incorrect. -/
theorem PositiveHeatKernel.heatLogDensity_renormalized (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    heatLogDensity n (K.renormalizedDensity c) t x y =
      heatLogDensity n K.density t x y - Real.log c := by
  unfold heatLogDensity renormalizedDensity
  rw [Real.log_mul hc.ne' (K.density_ne_zero ht x y)]
  ring


/-- The actual unit ball has mass one under its own volume normalization.
The positivity hypothesis also excludes infinite original ball volume. -/
theorem renormalizedRiemannianVolume_unitBall
    (g : SmoothRiemannianMetric I M) (p : M)
    (hc : 0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)) :
    renormalizedRiemannianVolume g
      ((riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
      (riemannianBallOf g p 1) = 1 := by
  let c := (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)
  have hfin : riemannianVolumeMeasure I M g (riemannianBallOf g p 1) ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp hc).2.ne
  have he : ENNReal.ofReal c = riemannianVolumeMeasure I M g (riemannianBallOf g p 1) :=
    ENNReal.ofReal_toReal hfin
  change (ENNReal.ofReal c⁻¹ • riemannianVolumeMeasure I M g) (riemannianBallOf g p 1) = 1
  rw [Measure.smul_apply, smul_eq_mul, ← he,
    ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- Reference normalization changes no spatial gradient of the logarithmic density. -/
theorem PositiveHeatKernel.grad_heatLogDensity_renormalized (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    gradFun g (heatLogDensity n (K.renormalizedDensity c) t x) y =
      gradFun g (heatLogDensity n K.density t x) y := by
  have he : heatLogDensity n (K.renormalizedDensity c) t x =
      (fun z => heatLogDensity n K.density t x z - Real.log c) :=
    funext (K.heatLogDensity_renormalized hc n ht x)
  rw [he, gradFun_sub g
    ((K.heatLogDensity_smooth n ht x).mdifferentiable (by simp) y)
    mdifferentiableAt_const, Geometry.Operator.gradFun_const, sub_zero]

/-- The same constant shift leaves the actual spatial Laplacian unchanged. -/
theorem PositiveHeatKernel.laplacian_heatLogDensity_renormalized (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    laplacian (LeviCivita g) g (heatLogDensity n (K.renormalizedDensity c) t x) y =
      laplacian (LeviCivita g) g (heatLogDensity n K.density t x) y := by
  have he : heatLogDensity n (K.renormalizedDensity c) t x =
      (fun z => heatLogDensity n K.density t x z - Real.log c) :=
    funext (K.heatLogDensity_renormalized hc n ht x)
  rw [he, laplacian_sub_const (LeviCivita g) g (Real.log c)
    ((K.heatLogDensity_smooth n ht x).mdifferentiable (by simp))]

/-- The pointed entropy density acquires exactly the logarithmic constant shift. -/
theorem PositiveHeatKernel.pointedEntropyDensity_renormalized (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    pointedEntropyDensity g n (K.renormalizedDensity c) t x y =
      pointedEntropyDensity g n K.density t x y - Real.log c := by
  rw [pointedEntropyDensity_eq, pointedEntropyDensity_eq,
    K.grad_heatLogDensity_renormalized hc n ht x y,
    K.laplacian_heatLogDensity_renormalized hc n ht x y,
    K.heatLogDensity_renormalized hc n ht x y]
  ring

/-- With a cutoff, the entropy shift is multiplied by its actual heat mass.
It is not generally minus log c alone. Integrability is explicit. -/
theorem PositiveHeatKernel.integral_entropyDensity_renormalized (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) (φ : M → ℝ)
    (hφ : Integrable φ (kernelMeasure g K.density t x))
    (hWφ : Integrable (fun y => pointedEntropyDensity g n K.density t x y * φ y)
      (kernelMeasure g K.density t x)) :
    (∫ y, pointedEntropyDensity g n (K.renormalizedDensity c) t x y * φ y
      ∂(renormalizedRiemannianVolume g c).withDensity
        (fun z => ENNReal.ofReal (K.renormalizedDensity c t x z))) =
      (∫ y, pointedEntropyDensity g n K.density t x y * φ y ∂kernelMeasure g K.density t x) -
        Real.log c * ∫ y, φ y ∂kernelMeasure g K.density t x := by
  rw [K.renormalized_kernelMeasure hc]
  simp_rw [K.pointedEntropyDensity_renormalized hc n ht x, sub_mul]
  rw [integral_sub hWφ (hφ.const_mul _), integral_const_mul]

end CheegerJiangNaber
