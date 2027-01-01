/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessSlice

/-! # Fixed-slice packing from independent ordinary-volume chart witnesses

The witnesses are chosen separately at each center. Their common numerical
volume floor is fixed first; no simultaneous source subsequence is used.
The compact ball closures are in the original slice topology.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M]

/-- Uniform ordinary-volume patches inside the half balls give finite packing
and relative compactness in the original slice. The patch and its chart can
be selected independently at every center, including on different extracted
source subsequences. The quantitative limit-volume transfer producing those
patches remains a separate geometric obligation. -/
theorem finite_cover_and_compact_slice_of_uniform_chart_patches
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I M)
    {t : ℝ} {S U : Set M} {r β : ℝ}
    (positiveRadius : 0 < r) (positiveVolume : 0 < β)
    (sameTime : S ⊆ 𝓢.slice t) (finiteVolume : 𝓢.sliceVolume t U ≠ ∞)
    (inside : ∀ q ∈ S, 𝓢.sliceBall q (r / 2) ⊆ U)
    (patch : ∀ q ∈ S, ∃ φ : RicciFlow.Geometry.SpacetimeChart I M 𝓢.time,
      φ ∈ 𝓢.atlas ∧ t ∈ φ.times ∧ ∃ V : Set φ.Carrier,
        IsOpen V ∧ 𝓢.chartSliceImage φ t V ⊆ 𝓢.sliceBall q (r / 2) ∧
        ENNReal.ofReal β ≤ riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) V)
    (compactBalls : ∀ q ∈ S, IsCompact (closure
      (((↑) : 𝓢.slice t → M) ⁻¹' 𝓢.sliceBall q r))) :
    (∃ C : Set M, C ⊆ S ∧ C.Finite ∧ S ⊆ ⋃ q ∈ C, 𝓢.sliceBall q r) ∧
      IsCompact (closure (((↑) : 𝓢.slice t → M) ⁻¹' S)) := by
  have lower (q : M) (hq : q ∈ S) :
      ENNReal.ofReal β ≤ 𝓢.sliceVolume t (𝓢.sliceBall q (r / 2)) := by
    obtain ⟨φ, member, ht, V, openV, contained, volume⟩ := patch q hq
    exact volume.trans (𝓢.le_sliceVolume member ht openV contained)
  have positive : 0 < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr positiveVolume
  exact ⟨𝓢.exists_finite_sliceBall_cover_of_sliceVolume_lower_bound
      positiveRadius positive sameTime finiteVolume lower inside,
    𝓢.isCompact_closure_slice_of_sliceVolume_lower_bound
      positiveRadius positive sameTime finiteVolume lower inside compactBalls⟩

end RicciFlow.VolumeDichotomy
