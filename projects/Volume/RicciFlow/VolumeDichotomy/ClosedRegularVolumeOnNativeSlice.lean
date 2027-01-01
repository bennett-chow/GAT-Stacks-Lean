/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeFromDistinguishedDensity
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Ordinary volume across all prescribed regular chart overlaps

On the native regular slice of each dimension, the volume obtained by
unweighting the distinguished probability is the Riemannian volume of
the actual slice metric. This permits integration over compact sets
meeting multiple members of the regular atlas.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- Pulling the ambient ordinary volume back along the native regular
slice inclusion gives the canonical slice metric volume, on all Borel sets. -/
theorem closedRegularSliceVolume_comap_native
    {J : Set ℝ} (Q : MetricFlowPair.{u} J) (hI : Q.times.OrdConnected)
    (hIn : Q.times.Nontrivial) (t : Q.times) (n : ℕ)
    (hearlier : ∃ a ∈ Q.times, a < (t : ℝ)) (hlater : ∃ b ∈ Q.times, (t : ℝ) < b) :
    letI := SliceManifold.sigmaCompactSpace (F := Q.flow) (t := (t : ℝ)) (n := n) hI hIn
    (closedRegularSliceVolume Q hI t).comap (SliceManifold.toSlice (F := Q.flow) (n := n) t.2) =
      riemannianVolumeMeasure (𝓡 n) (SliceManifold Q.flow t n)
        (SliceManifold.metric Q.flow t n) := by
  classical
  let S := SliceManifold Q.flow t n
  let : SigmaCompactSpace S := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace S := borelSpace_borelOf S
  let e := SliceManifold.toSlice (F := Q.flow) (n := n) t.2
  let ν := closedRegularSliceVolume Q hI t
  let μ := riemannianVolumeMeasure (𝓡 n) S (SliceManifold.metric Q.flow t n)
  change ν.comap e = μ
  have he : MeasurableEmbedding e := SliceManifold.measurableEmbedding_toSlice hI hIn t.2
  have localEq (z : S) : ∃ U ∈ 𝓝 z, (ν.comap e).restrict U = μ.restrict U := by
    obtain ⟨φ,⟨ht,hn⟩,p,rfl⟩ := z.exists_eq_toSliceManifold
    let i := φ.toSliceManifold ht hn
    let : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
    have hi := φ.isOpenEmbedding_toSliceManifold ht hn
    have hm : MeasurableEmbedding i := hi.measurableEmbedding
    refine ⟨range i,hi.isOpen_range.mem_nhds (mem_range_self p),?_⟩
    have inner : (ν.comap e).comap i = μ.comap i := by
      ext A hA
      rw [hm.comap_apply, he.comap_apply, ← image_comp, hm.comap_apply]
      change ν (φ.slice ⟨t,ht.1⟩ '' A) = μ (i '' A)
      rw [closedRegularSliceVolume_image Q hI φ ht hearlier hlater]
      exact riemannianVolumeMeasure_image_eq_of_injective_local_isometry _ _ _
        (φ.isLocalDiffeomorph_toSliceManifold ht hn) hi.injective
        (fun a v w => (φ.inner_sliceMetric_toSliceManifold ht hn a v w).symm) hA
    simpa only [hm.map_comap] using congrArg (Measure.map i) inner
  choose U hU eq using localEq
  obtain ⟨C,hC,hcover⟩ := countable_cover_nhds_of_sigmaCompact hU
  exact Measure.ext_of_biUnion_eq_univ hC hcover fun p _ => eq p

end RicciFlow.VolumeDichotomy
