/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationNeighborhood

/-! # A countable observation cover of the entire positive-gap domain -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b : ℝ}

/-- Every positive-gap pair, including the outer time faces, has a buffered
observation box whose image is a relative neighborhood in the kernel domain. -/
theorem exists_kernel_observation_neighborhood
    (w : (ℝ × M) × (ℝ × M)) (hw : w ∈ kernelDomain M a b) :
    ∃ B : KernelObservationBox I M a b,
      B.pointMap '' B.observationSet ∈ 𝓝[kernelDomain M a b] w := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U, hU, hpoints, _, hUc⟩ := exists_open_between_and_isCompact_closure
    (Set.Finite.isCompact (Set.toFinite {w.1.2, w.2.2})) isOpen_univ (subset_univ _)
  let V : Opens M := ⟨U, hU⟩
  let p : V := ⟨w.1.2, hpoints (by simp)⟩
  let q : V := ⟨w.2.2, hpoints (by simp)⟩
  obtain ⟨R, hR, hR1, hRq⟩ := exists_buffered_core_chart_ball (I := I) V q
  obtain ⟨S, hS, _, hSp⟩ := exists_buffered_core_chart_ball (I := I) V p
  have has := hw.1
  have hst := hw.2.1
  have htb := hw.2.2
  let δ := (w.1.1 - w.2.1) / 5
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B : KernelObservationBox I M a b := {
    source := V
    compactClosure := hUc
    laterChart := p
    earlierChart := q
    earlierCenter := toEuclidean (E := E) (extChartAt I q q)
    laterCenter := toEuclidean (E := E) (extChartAt I p p)
    earlierRadius := R / 2
    earlierOuterRadius := R
    laterRadius := S / 2
    laterOuterRadius := S
    earlierRadius_pos := by positivity
    earlierRadius_lt := by linarith
    earlierOuterRadius_le_one := hR1
    laterRadius_pos := by positivity
    laterRadius_lt := by linarith
    earlierBall := hRq
    laterBall := hSp
    earlier := w.2.1 + δ
    earlierBuffer := w.2.1 + 2 * δ
    laterBuffer := w.2.1 + 3 * δ
    later := w.2.1 + 4 * δ
    a_lt_earlier := by linarith
    earlier_lt_buffer := by linarith
    buffers_separated := by linarith
    buffer_lt_later := by linarith
    later_lt_b := by dsimp [δ]; linarith }
  refine ⟨B, ?_⟩
  exact B.image_mem_nhdsWithin_at_centers rfl rfl has htb
    (by dsimp [B, δ]; linarith) (by dsimp [B]; linarith)

/-- A countable family of the same closed boxes covers every positive-gap pair.
The selected images remain relative neighborhoods at their centers. -/
theorem exists_countable_kernel_observation_cover [SigmaCompactSpace M] :
    ∃ (ι : Type u) (_ : Countable ι) (B : ι → KernelObservationBox I M a b),
      kernelDomain M a b = ⋃ i, (B i).pointMap '' (B i).observationSet ∧
      ∀ w ∈ kernelDomain M a b, ∃ i,
        (B i).pointMap '' (B i).observationSet ∈ 𝓝[kernelDomain M a b] w := by
  classical
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  choose B hB using fun w : kernelDomain M a b =>
    exists_kernel_observation_neighborhood (I := I) w.val w.property
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.countable_cover_nhds
    (fun w => interior_mem_nhds.mpr (preimage_coe_mem_nhds_subtype.mpr (hB w)))
  let : Countable S := hSc.to_subtype
  have hn (w : kernelDomain M a b) : ∃ i : S,
      (B i.val).pointMap '' (B i.val).observationSet ∈ 𝓝[kernelDomain M a b] w.val := by
    have hh : w ∈ ⋃ z ∈ S, interior
        (Subtype.val ⁻¹' ((B z).pointMap '' (B z).observationSet)) := by rw [hSU]; trivial
    obtain ⟨z, hz, hzw⟩ := mem_iUnion₂.mp hh
    exact ⟨⟨z, hz⟩, preimage_coe_mem_nhds_subtype.mp (mem_interior_iff_mem_nhds.mp hzw)⟩
  refine ⟨S, inferInstance, fun i => B i.val, ?_, fun w hw => hn ⟨w, hw⟩⟩
  apply Subset.antisymm
  · intro w hw
    obtain ⟨i, hi⟩ := hn ⟨w, hw⟩
    exact mem_iUnion.mpr ⟨i, mem_of_mem_nhdsWithin hw hi⟩
  · intro w hw
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hw
    exact (B i.val).pointMap_mem_kernelDomain hz

end RicciFlow.Analysis.Heat.Evolving
