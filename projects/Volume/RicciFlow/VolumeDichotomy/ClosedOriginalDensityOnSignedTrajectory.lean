/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartLawOnTrajectory
import RicciFlow.VolumeDichotomy.ClosedOriginalSignedDensityComparison
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasKernelTransport

/-! # Equality of actual density laws along a whole signed trajectory

The comparison poles in the later slice may move through several physical
charts. The observable is the law of the earlier heat density against its
own transition measure. Only the earlier slice enters the cutoff integrals.
-/
noncomputable section
open Set Function Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.SmoothKernel Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Weak signed heat commutation on the prescribed chart pairs implies equality
of the laws along every integral curve of the actual later slice gradient. -/
theorem original_density_law_along_signed_trajectory
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full conc (σ ∘ κ) = P.originalSelectedSmoothLocus full conc σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
      ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_,interior_subset ht⟩) = z)
    (terminal : Q.flow.Slice ⟨h,full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h)
    (w : (closedLimitStrictPast Q full).Slice s) (t : (P.originalOpenPairs none).times)
    (before : (s : ℝ) < t) :
    let F := (P.originalOpenPairs none).flow
    let τ : (P.originalOpenPairs none).times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let U := P.originalAtlasSliceDomain σ K s 4
    let V := P.originalAtlasSliceDomain σ K t 4
    let e (x : U) := SliceManifold.toSlice (F := F) τ.2 x.val
    let m (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    let g := (SliceManifold.metric F s 4).restrictOpen U
    let g' := (SliceManifold.metric F t 4).restrictOpen V
    let hgt (u : F.SpaceTime → ℝ) (x : U) := u (x.val : F.regularPart)
    let later (u : F.SpaceTime → ℝ) (x : V) := u (x.val : F.regularPart)
    let H (p : F.Slice t) := ((F.kernel τ t before.le p).comap e).map
      (fun x : U => F.regularPartHeatKernel ⟨t,p⟩ (x.val : F.regularPart))
    ∀ u : F.SpaceTime → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (hgt u) →
      (∀ x, normGradSqFun g (hgt u) x = 1) → (∀ x, laplacian (LeviCivita g) g (hgt u) x = 0) →
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (later u) →
      (∀ i j (hs : (s : ℝ) ∈ interior (K i).lim.times) (ht : (t : ℝ) ∈ interior (K j).lim.times)
        (W : Opens (K i).lim.Carrier) (Y : Opens (K j).lim.Carrier),
        (W : Set (K i).lim.Carrier).Nonempty → (Y : Set (K j).lim.Carrier).Nonempty →
        RegularChartSignedHeatCommutation (K i).lim (K j).lim (interior_subset hs)
          (interior_subset ht) W Y
          (fun x => u ((K i).lim.toSpaceTime (x,⟨s,interior_subset hs⟩)))
          (fun y => u ((K j).lim.toSpaceTime (y,⟨t,interior_subset ht⟩)))) →
      ∀ (γ : ℝ → V) (J : Set ℝ), IsOpen J → IsPreconnected J →
        IsMIntegralCurveOn γ (gradientFun g' (later u)) J →
        ∀ a ∈ J, ∀ b ∈ J, H (m (γ a)) = H (m (γ b)) := by
  intro F τ U V e m g g' hgt later H u smooth unit harm smLater heat
  apply P.original_chart_law_on_signed_trajectory σ K t 4 u H smLater
  intro j ht _ φ d Y f η q curve
  obtain ⟨l,r,hq,onI⟩ := mem_nhds_iff_exists_Ioo_subset.mp curve
  have sol : IsMIntegralCurveOn η (gradientFun ((φ.metric d).restrictOpen Y) f) (Ioo l r) :=
    fun z hz => (onI hz).hasMFDerivWithinAt
  have ord := (P.original_strict_past_setting full conc).ordConnected_times none
  let : SigmaCompactSpace (SliceManifold F s 4) :=
    SliceManifold.sigmaCompactSpace ord (P.originalOpenPairs_nontrivial full none)
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let path (z : ℝ) := φ.toSpaceTime ((η z).val,d)
  have transport := P.original_signed_kernel_transport_on_atlas_slice full σ K u s
    (by decide : 0 < 4) j d before Y η isOpen_Ioo (fun i hs W nonempty =>
      heat i j hs ht W Y nonempty
      ⟨(η q).val,(η q).property⟩) smooth harm sol
  have law (v z : ℝ) (hv : v ∈ Ioo l r) (hz : z ∈ Ioo l r) (le : v ≤ z) :
      H (φ.slice d (η v).val) = H (φ.slice d (η z).val) :=
    P.original_density_law_of_signed_kernel_transport dim full pole conc h17 hthree σ hσ
      stable K cover terminal s w (hgt u) smooth unit harm path (fun _ => before) (Ioo l r)
      isOpen_Ioo v z le (fun _ hvr => ⟨hv.1.trans_le hvr.1,hvr.2.trans_lt hz.2⟩) transport
  filter_upwards [isOpen_Ioo.mem_nhds hq] with z hz
  rcases le_total z q with left | right
  · exact law z q hz hq left
  · exact (law q z hq hz right).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
