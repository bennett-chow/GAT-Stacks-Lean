/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted application of Peng Lu's affine disc comparison from
OriginalDiscCircleOrderSources.lean to the marked trace.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCircleOrder

/-! # Uniform comparison with the marked trace

The lower bound extends by upper semicontinuity. For the upper bound,
test the trace on short affine discs in a resolution chart. The local
background has to be continuous near the center for this comparison.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- A uniform error on the full-volume resolution open bounds the error
at every target point, with the same constant. -/
theorem trace_order (k : SmoothRiemannianMetric II Y)
    (e : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (Q : Y → E → ℝ)
    (he : ∀ p, e p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y)
    (hu : ∀ p, p ∈ (e p).source ∧ IsOpen (U p) ∧ U p ⊆ (e p).target ∧ e p p ∈ U p)
    (hq : ∀ p, ∀ z ∈ U p, ContinuousAt (Q p) z)
    (F : Y → ℝ) (hF : UpperSemicontinuous F) (hb : ∃ K : ℝ, ∀ x, |F x| ≤ K)
    (disc : ∀ p, ∀ (G : ℂ → E) (R : ℝ), 1 < R →
      (∀ z ∈ Metric.ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
      let W := fun z => F ((e p).symm (G z)) + Q p (G z)
      W 0 ≤ Real.circleAverage W 0 1)
    (G : Y → ℝ) (hG : Continuous G) {c : ℝ}
    (ha : ∀ᵐ y ∂riemannianVolumeMeasure II Y k, |F y - G y| ≤ c) :
    ∀ y, |F y - G y| ≤ c := by
  let μ := riemannianVolumeMeasure II Y k
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure k
  have hd : Dense {y | -c ≤ F y + -G y} := by
    apply Measure.dense_of_ae (μ := μ)
    filter_upwards [ha] with y hy
    rw [← sub_eq_add_neg]
    exact (abs_le.mp hy).1
  have closed : IsClosed {x | -c ≤ F x + -G x} :=
    (hF.add hG.neg.upperSemicontinuous).isClosed_preimage (-c)
  have high : ∀ᵐ x ∂μ, F x ≤ c + G x := by
    filter_upwards [ha] with x hx
    exact sub_le_iff_le_add.mp (abs_le.mp hx).2
  intro p
  refine abs_le.mpr ⟨?_, sub_le_iff_le_add.mpr ?_⟩
  · rw [sub_eq_add_neg]
    exact closure_minimal (Subset.refl _) closed (hd p)
  refine native_disc_circle_order k (e p) (U p) (Q p) F (fun x => c + G x) p
    (he p) (hu p).1 (hu p).2.1 (hu p).2.2.1 (hu p).2.2.2 (hq p)
    hF hb (continuous_const.add hG).upperSemicontinuous high ?_
  intro v hv
  exact disc p (fun z : ℂ => e p p + z • v) 2 one_lt_two
    (fun z hz => ⟨contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const), hv z hz⟩)

end MMPCheck
end
