/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LocalSmoothing
import RicciFlow.Analysis.Elliptic.RegularMeanData

/-! # From smoothing on regular charts to spatial density -/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Real

variable {Y : Type*} {J E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {center : J → Y} {chart : J → E → Y}

/-- Adding a constant multiple of a smooth bump preserves smoothness
in each of the chosen charts. -/
theorem SmoothInCharts.add_scaled {f g : Y → ℝ} {y : Y} (hf : SmoothInCharts center chart y f)
    (hg : SmoothInCharts center chart y g) (t : ℝ) :
    SmoothInCharts center chart y (fun z => f z + t * g z) :=
  fun i hi => (hf i hi).add (contDiffAt_const.mul (hg i hi))

variable [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
  {I : Type*} {D : I → LeviMean Y} {core K O : ℕ → Set Y} {U : Set Y}

/-- Local smoothing plus the controlled bump produces a replacement
for every intermediate function on a locally finite cover. -/
theorem HasRichbergCover.of_local_smoothing
    (cover : ∀ y ∈ U, ∃ i, y ∈ core i) (reg : ∀ i, K i ⊆ U)
    (tail : ∀ y ∈ U, ∃ i, ∀ᶠ z in 𝓝 y, ∀ j ≥ i, z ∉ K j)
    (loc : ∀ i, HasLocalSmoothing D (SmoothInCharts center chart) U (core i) (K i) (O i)) :
    HasRichbergCover U (HasStrictMeans D) (SmoothInCharts center chart) core K O :=
  ⟨cover, reg, tail, fun i _ hu strict _ he =>
    (loc i).patch (fun _ _ _ hf hg t => hf.add_scaled hg t) hu strict he⟩

end Real

namespace MeasureTheory.RegularMassChart

open Real

variable {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] [CompactSpace Y] [MeasurableSpace X]
  {d : ℕ} {I : Type*} {D : I → LeviMean Y} {C : RegularMassChart X Y d}
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ : Measure X} {core K O : ℕ → Set Y}

/-- Local smoothing on the regular part suffices for the spatial
approximation used in the product identity. -/
theorem HasMeanData.dense_of_local (data : C.HasMeanData D τ P m)
    (cover : ∀ y ∈ range C.inclusion, ∃ i, y ∈ core i)
    (reg : ∀ i, K i ⊆ range C.inclusion)
    (tail : ∀ y ∈ range C.inclusion, ∃ i, ∀ᶠ z in 𝓝 y, ∀ j ≥ i, z ∉ K j)
    (loc : ∀ i, HasLocalSmoothing D
      (SmoothInCharts C.inclusion (fun x => C.inclusion ∘ C.chart x))
      (range C.inclusion) (core i) (K i) (O i)) :
    C.HasDenseSpatialVolumes τ P m :=
  data.dense (.of_local_smoothing cover reg tail loc)

end MeasureTheory.RegularMassChart
