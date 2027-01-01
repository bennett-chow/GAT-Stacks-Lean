/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTwoTests

/-! # Borel measurability of the regular-part heat density on an entire earlier slice -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] borelOf

private theorem regularPartHeatKernel_slice_near (hI : I.OrdConnected)
    (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (x z : F.SpaceTime) (hz : z ∈ F.regularPart)
    (hzx : z.time < x.time) :
    {y : F.Slice z.time | (⟨z.time,y⟩ : F.SpaceTime) ∈ F.regularPart} ∈ 𝓝 z.point ∧
    ContinuousAt (fun y : F.Slice z.time => F.regularPartHeatKernel x ⟨z.time,y⟩) z.point := by
  obtain ⟨φ,hφ,⟨p,t⟩,rfl⟩ := hz
  let s : I := ⟨t,φ.times_subset t.2⟩
  have he := φ.isOpenEmbedding_slice_of_leftAccumulation t
    (isLeftAccumulationTime_of_leftOpen hI hl s.property)
  have hk := φ.mem_kernelTimes_of_mem_nhdsWithin hI hφ s.property x.time.property hzx
  constructor
  · apply Filter.mem_of_superset (he.isOpen_range.mem_nhds (mem_range_self p))
    rintro _ ⟨q,rfl⟩
    exact φ.isRegularPoint (q,t) hφ
  · change ContinuousAt (fun y : F.Slice s => F.regularPartHeatKernel x ⟨s,y⟩) (φ.slice t p)
    rw [← he.continuousAt_iff]
    have h (q : φ.Carrier) : F.regularPartHeatKernel x ⟨s,φ.slice t q⟩ = φ.kernelDensity x t q :=
      regularPartHeatKernel_toSpaceTime_eq hI hl φ x ⟨t.2,hφ⟩ hzx q
    simpa only [Function.comp_def,h,RegularChart.toSpaceTime_time] using
      (φ.continuous_kernelDensity x hk).continuousAt (x := p)

/-- The intrinsic heat density, set to zero on the singular part as in Bamler
II Definition 9.14, is Borel on every strictly earlier slice. -/
theorem measurable_regularPartHeatKernel_slice (hI : I.OrdConnected)
    (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (x : F.SpaceTime) (s : I) (hsx : s < x.time) :
    Measurable (fun y : F.Slice s => F.regularPartHeatKernel x ⟨s,y⟩) := by
  let B := {y : F.Slice s | (⟨s,y⟩ : F.SpaceTime) ∈ F.regularPart}
  let u := fun y : F.Slice s => F.regularPartHeatKernel x ⟨s,y⟩
  have near (y) (hy : y ∈ B) := regularPartHeatKernel_slice_near hI hl x ⟨s,y⟩ hy hsx
  have hB : IsOpen B := isOpen_iff_mem_nhds.mpr (fun y hy => (near y hy).1)
  have hc : ContinuousOn u B := fun y hy => (near y hy).2.continuousWithinAt
  have hz : ∀ y ∉ B, u y = 0 := fun _ hy =>
    regularPartHeatKernel_of_not_mem (fun h => hy h.1)
  apply measurable_of_restrict_of_restrict_compl hB.measurableSet hc.domRestrict.measurable
  have he : Bᶜ.domRestrict u = fun _ => 0 := funext fun y => hz y y.property
  rw [he]
  exact measurable_const

end BryantBlueprint
