/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.StaticHeatPDE

/-!
# Static conjugate heat evolution of measures

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
second assertion, second half, static case: the backward evolution of a finite measure `μ` by the
static conjugate heat kernels has the density
`V(r, y) = ∫ H_g(r, x, y) dμ(x)` against the Riemannian volume, and `V` solves the heat equation
in `r`; equivalently `v(t) := V(t₀ - t)` solves the conjugate heat equation
`-∂_t v = Δ_g v` (the trace term of the source vanishes for a static metric).

- `measureHeatDensity g μ r y = ∫ H_g(r, x, y) dμ(x)`;
- `continuous_measureHeatDensity`, `measureHeatDensity_nonneg`;
- `measureHeatDensity_semigroup`: `V(r) = ∫ H(r - m, ·, z) V(m, z) dg(z)` for `0 < m < r`;
- `isHeatOnStationary_measureHeatDensity`: `V` is a classical solution of the heat equation on
  every `[a, b]` with `0 < a`;
- `staticHeatKernel_comp_eq_withDensity`: `κ_{s,t} ∘ μ = V(t - s, ·) dg` for `s < t`;
- `measureHeatDensity_withDensity_eq_integral`: for `μ = v dg` with `v ≥ 0` continuous,
  `V(r, y) = ∫ v dν_{y, s + r; s}`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOnStationary)
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The static heat evolution of a measure: `V(r, y) = ∫ H_g(r, x, y) dμ(x)`. -/
def measureHeatDensity (g : SmoothRiemannianMetric I M) (μ : Measure M) (r : ℝ) (y : M) : ℝ :=
  ∫ x, heatKernel g r x y ∂μ

/-- The heat evolution of a measure is nonnegative at positive times. -/
theorem measureHeatDensity_nonneg (g : SmoothRiemannianMetric I M) (μ : Measure M) {r : ℝ}
    (hr : 0 < r) (y : M) : 0 ≤ measureHeatDensity g μ r y :=
  integral_nonneg fun x => heatKernel_nonneg g hr x y

/-- At a positive time the heat kernel is integrable in its first variable against any finite
measure. -/
theorem integrable_heatKernel_left (g : SmoothRiemannianMetric I M) (μ : Measure M)
    [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r) (y : M) :
    Integrable (fun x => heatKernel g r x y) μ := by
  have := borelSpace_borelOf M
  obtain ⟨C, hC⟩ := exists_heatKernel_le g hr
  refine Integrable.of_bound (heatKernel_left_contMDiff g hr y).continuous.aestronglyMeasurable
    C (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (heatKernel_nonneg g hr x y)]
  exact hC x y

/-- At positive times the heat evolution of a finite measure is continuous. -/
theorem continuous_measureHeatDensity (g : SmoothRiemannianMetric I M) (μ : Measure M)
    [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r) : Continuous (measureHeatDensity g μ r) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨C, hC⟩ := exists_heatKernel_le g hr
  refine continuous_of_dominated (bound := fun _ => C)
    (fun y => (heatKernel_left_contMDiff g hr y).continuous.aestronglyMeasurable)
    (fun y => ae_of_all _ fun x => ?_) (integrable_const C)
    (ae_of_all _ fun x => (heatKernel_right_contMDiff g hr x).continuous)
  rw [Real.norm_of_nonneg (heatKernel_nonneg g hr x y)]
  exact hC x y

/-- **The semigroup law for the heat evolution of a measure.** For `0 < m < r`,
`V(r, y) = ∫ H_g(r - m, y, z) V(m, z) dg(z)`. -/
theorem measureHeatDensity_semigroup (g : SmoothRiemannianMetric I M) (μ : Measure M)
    [IsFiniteMeasure μ] {m r : ℝ} (hm : 0 < m) (hmr : m < r) (y : M) :
    measureHeatDensity g μ r y =
      ∫ z, heatKernel g (r - m) y z * measureHeatDensity g μ m z
        ∂riemannianVolumeMeasure I M g := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hrm : 0 < r - m := sub_pos.mpr hmr
  obtain ⟨C₁, hC₁⟩ := exists_heatKernel_le g hm
  obtain ⟨C₂, hC₂⟩ := exists_heatKernel_le g hrm
  have h1 : Continuous fun q : M × M => heatKernel g m q.1 q.2 :=
    continuous_heatKernel_uncurry g hm
  have h2 : Continuous fun q : M × M => heatKernel g (r - m) q.2 y :=
    (heatKernel_left_contMDiff g hrm y).continuous.comp' continuous_snd
  have hint : Integrable (Function.uncurry fun x z => heatKernel g m x z *
      heatKernel g (r - m) z y) (μ.prod (riemannianVolumeMeasure I M g)) := by
    refine Integrable.of_bound (h1.mul h2).aestronglyMeasurable (C₁ * C₂)
      (ae_of_all _ fun q => ?_)
    change ‖heatKernel g m q.1 q.2 * heatKernel g (r - m) q.2 y‖ ≤ C₁ * C₂
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg g hm _ _),
      Real.norm_of_nonneg (heatKernel_nonneg g hrm _ _)]
    exact mul_le_mul (hC₁ _ _) (hC₂ _ _) (heatKernel_nonneg g hrm _ _)
      ((heatKernel_nonneg g hm q.1 q.2).trans (hC₁ q.1 q.2))
  calc measureHeatDensity g μ r y
      = ∫ x, ∫ z, heatKernel g m x z * heatKernel g (r - m) z y
          ∂riemannianVolumeMeasure I M g ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [heatKernel_convolution g hrm hm x y, add_sub_cancel]
    _ = ∫ z, ∫ x, heatKernel g m x z * heatKernel g (r - m) z y ∂μ
          ∂riemannianVolumeMeasure I M g := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [integral_mul_const, heatKernel_symm g (r - m) z y, mul_comm, measureHeatDensity]

/-- **The heat evolution of a finite measure solves the heat equation** on every `[a, b]` with
`0 < a`. -/
theorem isHeatOnStationary_measureHeatDensity [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsHeatOnStationary (RealTimeInterval.closed a b hab) g (measureHeatDensity g μ) := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hm : 0 < a / 2 := half_pos ha
  have hma : a / 2 < a := half_lt_self ha
  have hw := continuous_measureHeatDensity g μ hm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hint : Integrable (measureHeatDensity g μ (a / 2)) (riemannianVolumeMeasure I M g) :=
    Integrable.of_bound hw.aestronglyMeasurable C (ae_of_all _ fun y => hC y (mem_univ y))
  refine isHeatOnStationary_congr_closed
    (isHeatOnStationary_integral_staticHeatKernel g hma hab hint) fun r hr => funext fun y => ?_
  have hmr : a / 2 < r := hma.trans_le hr.1
  rw [integral_staticHeatKernel g hmr, measureHeatDensity_semigroup g μ hm hmr y]

/-- **The conjugate heat evolution of a measure has the heat density.** For `s < t` and a finite
measure `μ`, `κ_{s,t} ∘ μ = V(t - s, ·) dg` with `V(r, y) = ∫ H_g(r, x, y) dμ(x)`. -/
theorem staticHeatKernel_comp_eq_withDensity (g : SmoothRiemannianMetric I M) {s t : ℝ}
    (hst : s < t) (μ : Measure M) [IsFiniteMeasure μ] :
    staticHeatKernel g s t ∘ₘ μ = (riemannianVolumeMeasure I M g).withDensity
      (fun y => ENNReal.ofReal (measureHeatDensity g μ (t - s) y)) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hτ : 0 < t - s := sub_pos.mpr hst
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), withDensity_apply _ hA]
  have hrow (x : M) : staticHeatKernel g s t x A =
      ∫⁻ y in A, ENNReal.ofReal (heatKernel g (t - s) x y) ∂riemannianVolumeMeasure I M g :=
    staticHeatKernel_apply g hst x A
  simp_rw [hrow]
  have hmeas : Measurable
      (Function.uncurry fun x y => ENNReal.ofReal (heatKernel g (t - s) x y)) :=
    (continuous_heatKernel_uncurry g hτ).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [measureHeatDensity, ofReal_integral_eq_lintegral_ofReal
    (integrable_heatKernel_left g μ hτ y) (ae_of_all _ fun x => heatKernel_nonneg g hτ x y)]

/-- For a measure `v dg` with `v ≥ 0` continuous, the heat evolution of the measure is the heat
evolution of `v`: `V(r, y) = ∫ v dν_{y, s + r; s}` for `r > 0`. -/
theorem measureHeatDensity_withDensity_eq_integral (g : SmoothRiemannianMetric I M)
    {v : M → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) {s t : ℝ} (hst : s < t) (y : M) :
    measureHeatDensity g ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (v x))) (t - s) y = ∫ x, v x ∂staticHeatKernel g s t y := by
  have := borelSpace_borelOf M
  rw [measureHeatDensity, integral_withDensity_eq_integral_toReal_smul
    hv.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_staticHeatKernel g hst]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hv0 x), smul_eq_mul, heatKernel_symm g (t - s) x y, mul_comm]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Uniqueness of continuous densities.** Two continuous nonnegative densities defining the
same measure against the Riemannian volume are equal. -/
theorem eq_of_withDensity_ofReal_eq (g : SmoothRiemannianMetric I M) {f₁ f₂ : M → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₁0 : ∀ x, 0 ≤ f₁ x) (h₂0 : ∀ x, 0 ≤ f₂ x)
    (h : (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (f₂ x))) :
    f₁ = f₂ := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h₁.continuousOn
  have hint : Integrable f₁ (riemannianVolumeMeasure I M g) :=
    Integrable.of_bound h₁.aestronglyMeasurable C (ae_of_all _ fun y => hC y (mem_univ y))
  have hae := (withDensity_eq_iff h₁.measurable.ennreal_ofReal.aemeasurable
    h₂.measurable.ennreal_ofReal.aemeasurable hint.lintegral_lt_top.ne).mp h
  have heq := (Continuous.ae_eq_iff_eq (riemannianVolumeMeasure I M g)
    (ENNReal.continuous_ofReal.comp' h₁) (ENNReal.continuous_ofReal.comp' h₂)).mp hae
  funext x
  exact (ENNReal.ofReal_eq_ofReal_iff (h₁0 x) (h₂0 x)).mp (congrFun heq x)

end RicciFlow.Analysis.Heat.SmoothKernel

end
