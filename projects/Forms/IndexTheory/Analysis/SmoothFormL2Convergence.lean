import IndexTheory.Analysis.SmoothFormL2Pairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence in the actual alternating L² space -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Almost-everywhere convergence of the exterior-metric squared error,
with one integrable dominating function, gives convergence in the actual
alternating tensor L² space. Pointwise convergence alone is not an input. -/
theorem tendsto_smoothFormToAlternatingL2_of_dominated_exterior_normSq
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : ι → DifferentialForm I M k)
    (β : DifferentialForm I M k) (b : M → ℝ)
    (hb : Integrable b (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      metricExteriorInnerAt g x ((α i - β) x) ((α i - β) x) ≤ b x)
    (hlim : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      Tendsto (fun i => metricExteriorInnerAt g x ((α i - β) x) ((α i - β) x))
        l (𝓝 0)) :
    Tendsto (fun i => smoothFormToAlternatingL2 g k (α i)) l
      (𝓝 (smoothFormToAlternatingL2 g k β)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let f := fun i x => metricExteriorInnerAt g x ((α i - β) x) ((α i - β) x)
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ :=
    Eventually.of_forall fun i => (integrable_metricExteriorInnerAt g (α i - β) (α i - β)).aestronglyMeasurable
  have hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ b x := by
    filter_upwards [hbound] with i hi
    filter_upwards [hi] with x hx
    simpa only [f, Real.norm_eq_abs,
      abs_of_nonneg (metricExteriorInnerAt_self_nonneg g x ((α i - β) x))] using hx
  have hint := tendsto_integral_filter_of_dominated_convergence b hm hd hb hlim
  have hsq : Tendsto (fun i => ‖smoothFormToAlternatingL2 g k (α i) -
      smoothFormToAlternatingL2 g k β‖ ^ 2) l (𝓝 0) := by
    have h := hint.const_mul (k.factorial : ℝ)
    simp only [integral_zero, mul_zero] at h
    convert h using 1
    ext i
    rw [← map_sub, ← real_inner_self_eq_norm_sq, smoothFormToAlternatingL2_inner]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

end IndexTheory.Analysis
