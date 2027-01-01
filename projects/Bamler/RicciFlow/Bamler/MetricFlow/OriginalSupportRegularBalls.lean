/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportPastRegularChart
import RicciFlow.Bamler.Spacetime.RegularPartDistance
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.ChartRealization
/-! # Exact full-radius balls of the original strict-past support flow
The canonical original chart identifies regular slice distances, entire slice
balls at their unchanged radius, and slice volumes with the original Ricci flow.
The terminal support point remains excluded. These are original-data input
bridges for corrected Bamler III §15(g), not the full limiting extension theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.SmoothFlow
open MetricFlow
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- The actual support restriction has the original Riemannian regular slice distance. -/
theorem regularSliceEDist_ricciFlowHeatKernelSupportPast
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)
    ∀ (t : ↥(J ∩ Iio T)) (x y : F.Slice t),
      F.regularSliceEDist t x y = riemannianEDistOf (I := 𝓡 n) (g t) x.val y.val := by
  intro F t x y
  let c := ricciFlowHeatKernelSupportPastRegularChart hJ hl hf hK hT pole
  have ht : (t : ℝ) ∈ c.openTimes := ⟨t.2, self_mem_nhdsWithin⟩
  exact le_antisymm (F.regularSliceEDist_le_riemannianEDistOf (t := t) c ht x.val y.val)
    (F.edist_le_regularSliceEDist (t := t) x y)

/-- Every regular-spacetime slice ball is the image of the original ball at the SAME radius. -/
theorem sliceBall_ricciFlowHeatKernelSupportPast
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)
    let c := ricciFlowHeatKernelSupportPastRegularChart hJ hl hf hK hT pole
    ∀ (hIn : (J ∩ Iio T).Nontrivial)
      (hcompat : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (t : ↥(J ∩ Iio T)) (x : M) (r : ℝ),
    (F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat).sliceBall
      (c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩)) r =
        (fun y : M => c.toRegularPartChart (y, ⟨t, t.2, self_mem_nhdsWithin⟩)) ''
          riemannianBallOf (g t) x r := by
  intro F c hIn hcompat t x r
  let S := F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat
  have hdist (a : M) (z : F.Slice t) (hz : (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) :
      S.sliceEDist t (c.toRegularPartChart (a, ⟨t, t.2, self_mem_nhdsWithin⟩))
        ⟨⟨t, z⟩, hz⟩ = riemannianEDistOf (I := 𝓡 n) (g t) a z.val := by
    exact (F.regularPartSpacetime_sliceEDist (hJ.inter ordConnected_Iio) hIn hcompat t
      (c.slice ⟨t, t.2⟩ a) z
      (c.toRegularPartChart (a, ⟨t, t.2, self_mem_nhdsWithin⟩)).2 hz).trans
        (regularSliceEDist_ricciFlowHeatKernelSupportPast hJ hl hf hK hT pole t _ z)
  ext z
  constructor
  · intro hz
    have hzt : z.val.time = t := Subtype.ext hz.1
    rcases z with ⟨⟨tz, zp⟩, hzreg⟩
    dsimp only at hzt
    subst tz
    refine ⟨zp.val, ?_, ?_⟩
    · have hd := hz.2
      change S.sliceEDist t (c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩))
        ⟨⟨t, zp⟩, hzreg⟩ < ENNReal.ofReal r at hd
      exact (hdist x zp hzreg).symm.trans_lt hd
    · apply Subtype.ext
      rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rfl, ?_⟩
    change S.sliceEDist t (c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩))
      (c.toRegularPartChart (y, ⟨t, t.2, self_mem_nhdsWithin⟩)) < ENNReal.ofReal r
    exact (hdist x (c.slice ⟨t, t.2⟩ y)
      (c.toRegularPartChart (y, ⟨t, t.2, self_mem_nhdsWithin⟩)).2).trans_lt hy

/-- The actual regular-spacetime slice ball has exactly the original Riemannian volume. -/
theorem sliceVolume_ball_ricciFlowHeatKernelSupportPast
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)
    let c := ricciFlowHeatKernelSupportPastRegularChart hJ hl hf hK hT pole
    ∀ (hIn : (J ∩ Iio T).Nontrivial)
      (hcompat : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (t : ↥(J ∩ Iio T)) (x : M) (r : ℝ),
    (F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat).sliceVolume t
      ((F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat).sliceBall
        (c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩)) r) =
      riemannianVolumeMeasure (𝓡 n) M (g t) (riemannianBallOf (g t) x r) := by
  intro F c hIn hcompat t x r
  let S := F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat
  have ht : (t : ℝ) ∈ c.openTimes := ⟨t.2, self_mem_nhdsWithin⟩
  apply le_antisymm
  · apply RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
      (𝓢 := S) (φ := c.toRegularPartChart) ⟨c, rfl⟩ ht
    rw [sliceBall_ricciFlowHeatKernelSupportPast hJ hl hf hK hT pole]
    rintro z ⟨y, hy, rfl⟩
    exact ⟨y, hy, ht, rfl⟩
  · exact c.volume_riemannianBallOf_le_sliceVolume (hJ.inter ordConnected_Iio) hIn hcompat x ht r

end Bamler.SmoothFlow
