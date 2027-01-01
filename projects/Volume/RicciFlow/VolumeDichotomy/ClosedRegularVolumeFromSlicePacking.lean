/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeOnNativeSlice
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLocalVolume

/-! # Native slice packing and ordinary volume on the chosen limit

The volume used in the singular-set shell estimate is defined by finite
packings of regular charts. It bounds the ordinary measure obtained from the
distinguished density on the image of every open part of a native regular
slice. This comparison also applies when the set meets several charts.
-/

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

universe u

attribute [local instance] borelOf

/-- The metric volume on a native open regular slice is bounded by the
packing volume in the original spacetime. -/
theorem closedRegularSlice_metricVolume_le_packing
    {J : Set ℝ} {F : MetricFlow.{u} J} (hI : J.OrdConnected) (hIn : J.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} {n : ℕ} {U : Set (SliceManifold F t n)} (hU : IsOpen U) :
    letI := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
    riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n) U ≤
      (F.regularPartSpacetime hI hIn hcompat).sliceVolume t (SliceManifold.val '' U) := by
  classical
  let _ := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  let c (z : SliceManifold F t n) : F.SpaceTime := (z : F.regularPart)
  have image_eq : ((↑) : F.regularPart → F.SpaceTime) ⁻¹' (c '' U) =
      SliceManifold.val '' U := by
    ext z
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, Subtype.ext he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [← image_eq]
  apply volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry hI hIn hcompat
    (SliceManifold.metric F t n) hU
    (fun _ _ _ _ he => SliceManifold.ext (Subtype.ext he))
    (fun y _ => (y : F.regularPart).property)
  intro y hy
  obtain ⟨φ, ⟨ht, hn⟩, p, rfl⟩ := y.exists_eq_toSliceManifold
  let : Nonempty φ.Carrier := ⟨p⟩
  let e := φ.sliceManifoldPartialDiffeomorph ht hn
  have hp : φ.toSliceManifold ht hn p ∈ e.target := by
    rw [show e.target = range (φ.toSliceManifold ht hn) from
      φ.sliceManifoldPartialDiffeomorph_target ht hn]
    exact mem_range_self p
  refine ⟨φ, hn, e.target ∩ U, e.open_target.inter hU, ⟨hp, hy⟩, inter_subset_right,
    e.symm, e.contMDiffOn_invFun.mono inter_subset_left, ht.1, ?_⟩
  intro z hz
  have he : e (e.symm z) = z := e.right_inv' hz.1
  refine ⟨(congrArg c he).symm, ?_⟩
  have hd (v : TangentSpace (𝓡 n) z) :
      mfderiv (𝓡 φ.dim) (𝓡 n) e (e.symm z) (mfderiv (𝓡 n) (𝓡 φ.dim) e.symm z v) = v := by
    have hloc : (fun q => e (e.symm q)) =ᶠ[𝓝 z] id :=
      eventuallyEq_of_mem (e.open_target.mem_nhds hz.1) fun q hq => e.right_inv' hq
    have hcomp := mfderiv_comp z (e.mdifferentiableAt (by decide) (e.map_target hz.1))
      (e.symm.mdifferentiableAt (by decide) hz.1)
    have hv := DFunLike.congr_fun hcomp v
    change mfderiv (𝓡 n) (𝓡 n) (fun q => e (e.symm q)) z v = _ at hv
    rw [hloc.mfderiv_eq, mfderiv_id] at hv
    exact hv.symm
  intro v w
  have inner := φ.inner_sliceMetric_toSliceManifold ht hn (e.symm z)
    (mfderiv (𝓡 n) (𝓡 φ.dim) e.symm z v) (mfderiv (𝓡 n) (𝓡 φ.dim) e.symm z w)
  change (SliceManifold.metric F t n).inner (e (e.symm z))
    (mfderiv _ _ e _ _) (mfderiv _ _ e _ _) = _ at inner
  rw [hd, hd] at inner
  rw [← inner, he]

/-- The unweighted distinguished measure of a regular open region is
controlled by the same native packing volume used for the shell bound. -/
theorem closedRegularSliceVolume_image_le_packing
    {J : Set ℝ} (Q : MetricFlowPair.{u} J) (hI : Q.times.OrdConnected)
    (hIn : Q.times.Nontrivial)
    (hcompat : ∀ φ ψ : Q.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (t : Q.times) (n : ℕ) (hearlier : ∃ a ∈ Q.times, a < (t : ℝ))
    (hlater : ∃ b ∈ Q.times, (t : ℝ) < b)
    {U : Set (SliceManifold Q.flow t n)} (hU : IsOpen U) :
    closedRegularSliceVolume Q hI t (SliceManifold.toSlice t.2 '' U) ≤
      (Q.flow.regularPartSpacetime hI hIn hcompat).sliceVolume t (SliceManifold.val '' U) := by
  let _ := SliceManifold.sigmaCompactSpace (F := Q.flow) (t := (t : ℝ)) (n := n) hI hIn
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  have hi := SliceManifold.measurableEmbedding_toSlice (F := Q.flow) (n := n) hI hIn t.2
  rw [← hi.comap_apply, closedRegularSliceVolume_comap_native Q hI hIn t n hearlier hlater]
  exact closedRegularSlice_metricVolume_le_packing hI hIn hcompat hU

end RicciFlow.VolumeDichotomy
