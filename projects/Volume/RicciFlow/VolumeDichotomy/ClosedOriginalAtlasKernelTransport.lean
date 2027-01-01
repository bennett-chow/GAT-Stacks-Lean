/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice
import RicciFlow.VolumeDichotomy.ClosedRegularChartKernelTransportNeighborhood
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback

/-! # Signed translation of the actual kernel on a whole original atlas slice

A later gradient curve is fixed before covering the earlier slice. At each earlier
point a chart cylinder fits strictly between the two times. The transition
density and transport equation then agree under the actual slice isometries.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

private theorem harmonicOnChart {I : Set ℝ} {F : MetricFlow.{u} I}
    (A : F.RegularChart) {s : ℝ} {n : ℕ} (ht : s ∈ A.openTimes) (dim : A.dim = n)
    (U : Opens (SliceManifold F s n)) [SigmaCompactSpace U]
    (inside : ∀ p, A.toSliceManifold ht dim p ∈ U)
    (w : U → ℝ) (sw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w)
    (hw : ∀ x, let m := (SliceManifold.metric F s n).restrictOpen U
      laplacian (LeviCivita m) m w x = 0) :
    let f (y : A.Carrier) := w ⟨A.toSliceManifold ht dim y,inside y⟩
    ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ f ∧ ∀ W : Opens A.Carrier, ∀ y : W,
      let g := (A.metric s).restrictOpen W
      laplacian (LeviCivita g) g (f ∘ Subtype.val) y = 0 := by
  subst n
  intro f
  let m := (SliceManifold.metric F s A.dim).restrictOpen U
  have smooth : ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ f := by
    intro p
    let T : Opens A.Carrier := ⊤
    let y : T := ⟨p, mem_univ p⟩
    obtain ⟨e,_⟩ :=
      closedRegularChart_open_pullback_to_open_slice A ht rfl T U (fun q => inside q.val)
    apply (isLocalDiffeomorph_subtype_val (I := 𝓡 A.dim) T y).contMDiffAt_of_comp
    exact (sw.comp e.contMDiff).contMDiffAt
  refine ⟨smooth,?_⟩
  intro W y g
  let e (a : W) : U := ⟨A.toSliceManifold ht rfl a.val,inside a.val⟩
  obtain ⟨he,metric⟩ :=
    closedRegularChart_open_pullback_to_open_slice A ht rfl W U (fun q => inside q.val)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 A.dim) W.isOpen)
  have h := laplacian_localPull m e he ⟨w,sw⟩ y
  change laplacian (LeviCivita (localPullMetric m e he)) (localPullMetric m e he)
    (f ∘ Subtype.val) y = _ at h
  change localPullMetric m e he = g at metric
  rw [metric] at h
  exact h.trans (hw _)

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On the common original atlas, weak signed heat commutation implies the
pointwise pole-translation PDE and its joint first-derivative continuity on
the entire earlier open slice, for every signed curve in the later chart. -/
theorem original_signed_kernel_transport_on_atlas_slice
    (full : Q.times = Iic h) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ) (s : ℝ) {n : ℕ} (hn : 0 < n)
    (j : ι) (d : (K j).lim.times) (hsd : s < d) (V : Opens (K j).lim.Carrier)
    (γ : ℝ → V) {J : Set ℝ} (hJ : IsOpen J)
    (H : ∀ i (ht : s ∈ interior (K i).lim.times) (W : Opens (K i).lim.Carrier),
      (W : Set (K i).lim.Carrier).Nonempty → RegularChartSignedHeatCommutation (K i).lim (K j).lim
        (interior_subset ht) d.2 W V
        (fun y => u ((K i).lim.toSpaceTime (y, ⟨s, interior_subset ht⟩)))
        (fun y => u ((K j).lim.toSpaceTime (y, d)))) :
    let F := (P.originalOpenPairs none).flow
    let U := P.originalAtlasSliceDomain σ K s n
    let m := (SliceManifold.metric F s n).restrictOpen U
    let w (x : U) := u (x.val : F.regularPart)
    let v (x : V) := u ((K j).lim.toSpaceTime (x.val,d))
    ∀ [SigmaCompactSpace U], ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w →
      (∀ x, laplacian (LeviCivita m) m w x = 0) →
      IsMIntegralCurveOn γ (gradientFun (((K j).lim.metric d).restrictOpen V) v) J →
      ClosedLineKernelTransport m w J (fun q x =>
        F.regularPartHeatKernel ((K j).lim.toSpaceTime ((γ q).val,d)) (x.val : F.regularPart)) := by
  classical
  intro F U m w v hU sw hw curve
  have ord : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full]; exact ordConnected_Iio
  have left (t : ℝ) (ht : t ∈ (P.originalOpenPairs none).times) :
      ∃ b ∈ (P.originalOpenPairs none).times, b < t := by
    have th : t < h := ht.1
    exact ⟨t-1,(P.originalOpenPairs_times full none).ge (show t-1 < h by linarith),by linarith⟩
  have represent (x : U) : ∃ i, ∃ ht : s ∈ interior (K i).lim.times, ∃ dim : (K i).lim.dim = n,
      ∃ p, (K i).lim.toSliceManifold ⟨interior_subset ht,
        mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩ dim p = x.val := by
    obtain ⟨i,h⟩ := mem_iUnion.mp x.property
    obtain ⟨ht,h⟩ := mem_iUnion.mp h
    obtain ⟨dim,p,hit⟩ := mem_iUnion.mp h
    exact ⟨i,ht,dim,p,hit⟩
  choose i ht dim p hit using represent
  let A (x : U) := (K (i x)).lim
  let times (x : U) : s ∈ (A x).openTimes :=
    ⟨interior_subset (ht x),mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (ht x))⟩
  have inside (x : U) (y : (A x).Carrier) : (A x).toSliceManifold (times x) (dim x) y ∈ U :=
    mem_iUnion.mpr ⟨i x,mem_iUnion.mpr ⟨ht x,mem_iUnion.mpr ⟨dim x,y,rfl⟩⟩⟩
  let f (x : U) (y : (A x).Carrier) := u ((A x).toSpaceTime (y,⟨s,(times x).1⟩))
  let k (q : ℝ) (x : U) := F.regularPartHeatKernel ((K j).lim.toSpaceTime ((γ q).val,d))
    (x.val : F.regularPart)
  have chartData (x : U) :=
    @harmonicOnChart _ F (A x) s n (times x) (dim x) U hU (inside x) w sw hw
  have localTest (x : U) :=
    closedRegularChart_kernel_transport_near_point (A x) (K j).lim ((dim x).symm ▸ hn)
      ord left ⟨s,(times x).1⟩ (ht x) d hsd V (f x) (fun y => u ((K j).lim.toSpaceTime (y, d)))
      (chartData x).1 (chartData x).2 (H (i x) (ht x)) γ hJ curve (p x)
  choose W contains transport using localTest
  let e (x : U) (z : W x) : U := ⟨(A x).toSliceManifold (times x) (dim x) z.val,inside x z.val⟩
  choose he metric using fun x : U => closedRegularChart_open_pullback_to_open_slice
    (A x) (times x) (dim x) (W x) U (fun y => inside x y.val)
  have emb (x : U) : Topology.IsOpenEmbedding (e x) :=
    .of_continuous_injective_isOpenMap (he x).contMDiff.continuous
      (fun a b same => Subtype.ext ((A x).injective_toSliceManifold (times x) (dim x)
        (congrArg Subtype.val same))) (he x).isOpenMap
  apply closedLine_kernel_transport_of_isometric_cover m w sw hJ k (fun x : U => (A x).dim)
    (fun x => ↥(W x)) e he emb (fun x => ⟨x,⟨p x,contains x⟩,Subtype.ext (hit x)⟩)
  intro x
  have isom : localPullMetric m (e x) (he x) = ((A x).metric s).restrictOpen (W x) :=
    metric x
  rw [isom]
  exact transport x

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
