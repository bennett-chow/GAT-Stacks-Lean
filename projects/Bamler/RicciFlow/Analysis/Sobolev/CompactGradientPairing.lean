/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity

/-! # Pairing a compactly supported weak gradient with a smooth function -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compactly supported finite-energy gradient pairs integrably with any
smooth function, even if the latter has infinite global energy. -/
theorem integrable_gradient_pairing_of_compact_support
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    {f h : M → ℝ} (hfK : tsupport f ⊆ K) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hfi : Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g f x))
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g h x))
      (riemannianVolumeMeasure I M g) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let A := K.indicator (fun x => g.inner x (gradientFun g h x) (gradientFun g h x))
  have hA : Integrable A μ :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((normGradSqFun_continuous g hh).continuousOn.integrableOn_compact hK)
  have hA0 : ∀ᵐ x ∂μ, 0 ≤ A x := Eventually.of_forall fun x => by
    exact Set.indicator_nonneg (fun y _ => metric_inner_self_nonneg g y _) x
  apply (Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul hfi hA
    (Eventually.of_forall fun x => metric_inner_self_nonneg g x _) hA0
    (measurable_inner_gradientFun g f h).aestronglyMeasurable _).1
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ K
  · simpa only [A, Set.indicator_of_mem hx] using
      SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
        (gradientFun g f x) (gradientFun g h x)
  · have hz := gradientFun_eq_zero_of_notMem_tsupport g (fun h => hx (hfK h))
    simp only [hz, map_zero, zero_apply, zero_pow (by decide : 2 ≠ 0), zero_mul, le_refl]

/-- Strong convergence of gradients on one common compact support preserves
pairing with a fixed smooth function. Genuine integrability precedes the limit. -/
theorem integral_gradient_pairing_tendsto_of_common_support
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    {v : ℕ → M → ℝ} {u h : M → ℝ}
    (hvK : ∀ j, tsupport (v j) ⊆ K) (huK : tsupport u ⊆ K)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hui : Integrable (fun x => g.inner x (gradientFun g u x) (gradientFun g u x))
      (riemannianVolumeMeasure I M g))
    (hei : ∀ j, Integrable (fun x => g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)) (riemannianVolumeMeasure I M g))
    (hel : Tendsto (fun j => ∫ x, g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => g.inner x (gradientFun g (v j) x) (gradientFun g h x))
      (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun j => ∫ x, g.inner x (gradientFun g (v j) x) (gradientFun g h x)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, g.inner x (gradientFun g u x) (gradientFun g h x)
        ∂riemannianVolumeMeasure I M g)) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let A := K.indicator (fun x => g.inner x (gradientFun g h x) (gradientFun g h x))
  let C := fun j x => g.inner x
    (gradientFun g (v j) x - gradientFun g u x) (gradientFun g h x)
  have hA : Integrable A μ :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((normGradSqFun_continuous g hh).continuousOn.integrableOn_compact hK)
  have hA0 : ∀ᵐ x ∂μ, 0 ≤ A x := Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun y _ => metric_inner_self_nonneg g y _) x
  have hC (j : ℕ) : Integrable (C j) μ ∧ |∫ x, C j x ∂μ| ≤
      Real.sqrt (∫ x, g.inner x (gradientFun g (v j) x - gradientFun g u x)
        (gradientFun g (v j) x - gradientFun g u x) ∂μ) * Real.sqrt (∫ x, A x ∂μ) := by
    apply Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul (hei j) hA
      (Eventually.of_forall fun x => metric_inner_self_nonneg g x _) hA0
    · have hm := ((measurable_inner_gradientFun g (v j) h).aestronglyMeasurable (μ := μ)).sub
        (measurable_inner_gradientFun g u h).aestronglyMeasurable
      change AEStronglyMeasurable (fun x =>
        g.inner x (gradientFun g (v j) x) (gradientFun g h x) -
        g.inner x (gradientFun g u x) (gradientFun g h x)) μ at hm
      simpa only [C, map_sub, sub_apply] using hm
    · apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ K
      · simpa only [A, C, Set.indicator_of_mem hx] using
          SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
            (gradientFun g (v j) x - gradientFun g u x) (gradientFun g h x)
      · have hv := gradientFun_eq_zero_of_notMem_tsupport g (fun h => hx (hvK j h))
        have hu := gradientFun_eq_zero_of_notMem_tsupport g (fun h => hx (huK h))
        simp only [C, hv, hu, sub_self, map_zero, zero_apply,
          zero_pow (by decide : 2 ≠ 0), zero_mul, le_refl]
  have hCl : Tendsto (fun j => ∫ x, C j x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using (hC j).2)
    simpa only [Real.sqrt_zero, zero_mul] using hel.sqrt.mul_const (Real.sqrt (∫ x, A x ∂μ))
  have hbase := integrable_gradient_pairing_of_compact_support g hK huK hh hui
  have he (j : ℕ) (x : M) : g.inner x (gradientFun g (v j) x) (gradientFun g h x) =
      C j x + g.inner x (gradientFun g u x) (gradientFun g h x) := by
    simp only [C, map_sub, sub_apply, sub_add_cancel]
  refine ⟨fun j => ((hC j).1.add hbase).congr
    (Eventually.of_forall fun x => (he j x).symm), ?_⟩
  have hl := hCl.add_const (∫ x, g.inner x (gradientFun g u x) (gradientFun g h x) ∂μ)
  simp only [zero_add] at hl
  apply hl.congr'
  apply Eventually.of_forall
  intro j
  dsimp only
  rw [← integral_add (hC j).1 hbase]
  exact integral_congr_ae (Eventually.of_forall fun x => (he j x).symm)

end RicciFlow.Analysis.Sobolev
