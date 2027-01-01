/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanApproximation
import RicciFlow.Analysis.Elliptic.SmoothChartMass

/-! # Spatial approximation in the product calculation

One needs smoothness only in regular charts, together with continuous
extension and the spatial volume formula. The smoothing argument works
on the full model and is then restricted to the regular part.
-/

open Set Filter Real
open scoped Topology ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  {d : ℕ} {I : Type*}

/-- The mean tests for the spatial class. Each admissible potential
extends with weak inequalities. For smooth strict representatives
the ordinary coordinate formula must compute the geometric measure. -/
structure HasMeanData (C : RegularMassChart X Y d) (D : I → LeviMean Y)
    (τ : Measure X) (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) : Prop where
  centers : ∀ x, Tendsto (C.inclusion ∘ C.chart x) (𝓝 0) (𝓝 (C.inclusion x))
  weak : ∀ u ∈ P, ∃ f : Y → ℝ, Continuous f ∧ u = f ∘ C.inclusion ∧
    ∀ y ∈ range C.inclusion, HasMeanBoundAt D 0 y f
  reference : ∃ a : Y → ℝ, Continuous a ∧ ∀ y ∈ range C.inclusion, HasStrictMeans D y a
  volume : ∀ f : Y → ℝ, Continuous f → (∀ y ∈ range C.inclusion, HasStrictMeans D y f) →
    (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
    f ∘ C.inclusion ∈ P ∧ (∀ x v, 0 ≤ (C.spatialMatrix (f ∘ C.inclusion) x).chartValue v) ∧
      Measurable (fun x => (C.spatialMatrix (f ∘ C.inclusion) x).topCoefficient) ∧
      m (f ∘ C.inclusion) = τ.withDensity fun x =>
        ENNReal.ofReal (C.spatialMatrix (f ∘ C.inclusion) x).topCoefficient

variable {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ : Measure X}
  {D : I → LeviMean Y} {C : RegularMassChart X Y d} {core K O : ℕ → Set Y}

/-- A reference, local smoothing patches and the smooth geometric
volume formula give the full spatial density assumption. -/
theorem HasMeanData.dense [CompactSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
    (data : C.HasMeanData D τ P m)
    (cover : HasRichbergCover (range C.inclusion) (HasStrictMeans D)
      (SmoothInCharts C.inclusion (fun x => C.inclusion ∘ C.chart x)) core K O) :
    C.HasDenseSpatialVolumes τ P m := by
  intro u hu
  obtain ⟨f, cf, rfl, hf⟩ := data.weak u hu
  obtain ⟨a, ca, ha⟩ := data.reference
  obtain ⟨b, lim, hb⟩ :=
    cover.dense (isMaxStableGerm_smoothInCharts data.centers) cf ca hf ha
  refine ⟨fun j => b j ∘ C.inclusion, ?_, fun j => ?_⟩
  · rw [Metric.tendstoUniformly_iff] at lim ⊢
    intro ε he
    filter_upwards [lim ε he] with j hj x using hj (C.inclusion x)
  · have sm (x : X) : ContDiffAt ℝ ∞ ((b j ∘ C.inclusion) ∘ C.chart x) 0 :=
      ((hb j).2 _ ⟨x, rfl⟩).2 x rfl
    obtain ⟨mem, formula⟩ := data.volume (b j) (hb j).1 (fun y hy => ((hb j).2 y hy).1) sm
    exact ⟨mem, ⟨b j, (hb j).1, rfl⟩, sm, formula⟩

end MeasureTheory.RegularMassChart
