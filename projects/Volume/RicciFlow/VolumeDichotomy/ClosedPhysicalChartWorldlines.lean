/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalStandardModelChart
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Fixed physical points of a closed-source regular chart

The transition into the ordinary full chart is locally independent of time.
Connectedness of the time band then gives one actual spatial point throughout.
The support restriction and the Euclidean model change preserve the literal
original pole and point coordinates.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Every native regular chart of an ordinary closed flow fixes the physical
spatial point on a connected time band in the chart interior. -/
theorem closedOrdinary_regular_chart_worldline {n : ℕ} [NeZero n] {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {W : Set ℝ}
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (hW : W.OrdConnected) (left : ∀ t ∈ W, ∃ s ∈ W, s < t)
    (flow : RicciFlow.Geometry.Flow.IsRicciFlowOn g W) (heat : IsEvolvingHeatKernelOn g W K)
    (φ : (metricFlowOfRicciFlowOn hW flow heat).RegularChart)
    {a b : ℝ} (band : Icc a b ⊆ φ.openTimes) (y : φ.Carrier) (s t : Icc a b) :
    (φ.slice ⟨s, (band s.2).1⟩ y : M) = φ.slice ⟨t, (band t.2).1⟩ y := by
  let F := metricFlowOfRicciFlowOn hW flow heat
  let ψ := regularChartOfRicciFlowOn hW left flow heat
  let coord (q : Icc a b) : M := φ.slice ⟨q, (band q.2).1⟩ y
  have fixed := transitionsTimeIndependent_of_isHConcentrated
    RicciFlow.Analysis.Heat.localInitialRegularity
    (isHConcentrated_metricFlowOfRicciFlowOn hW flow heat)
  have localConst : IsLocallyConstant coord := by
    apply (IsLocallyConstant.iff_eventually_eq coord).mpr
    intro q
    have hq := φ.times_subset (band q.2).1
    have openψ : (q : ℝ) ∈ ψ.openTimes := ⟨hq, self_mem_nhdsWithin⟩
    obtain ⟨χ, U, hU, J, hJ, eq⟩ := fixed φ ψ y (coord q) q (band q.2) openψ rfl
    have hy := mem_of_mem_nhds hU
    have anchor : coord q = χ y := congrArg (fun v : F.SpaceTime => (show M from v.point))
      (eq y hy q (band q.2).1 openψ.1 (mem_of_mem_nhdsWithin hq hJ))
    have incl : Tendsto (fun r : Icc a b => (r : ℝ)) (𝓝 q) (𝓝[W] (q : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto q,
        .of_forall fun r => φ.times_subset (band r.2).1⟩
    filter_upwards [incl hJ] with r hr
    exact (congrArg (fun v : F.SpaceTime => (show M from v.point))
      (eq y hy r (band r.2).1 (φ.times_subset (band r.2).1) hr)).trans anchor.symm
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact localConst.apply_eq_of_preconnectedSpace s t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
attribute [local instance] borelOf

/-- An arbitrary Euclidean model and an original kernel-support restriction
give the same time-independent physical points. Both isometries use the actual
original transition kernels on this band. -/
theorem closed_original_window_regular_chart_worldline
    {h : ℝ} (hh : 0 ≤ h) (j : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab j h hh).carrier) (p : N)
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab j h hh).carrier) (hconn : W.OrdConnected)
    (left : ∀ t ∈ W, ∃ s ∈ W, s < t) (before : ∀ t ∈ W, t < h)
    (φ : ((closedPoleHeatPair hh j g hg p).flow.restrict hW).RegularChart)
    {a b : ℝ} (band : Icc a b ⊆ φ.openTimes) (y : φ.Carrier) (s t : Icc a b) :
    (φ.slice ⟨s, (band s.2).1⟩ y).val = (φ.slice ⟨t, (band t.2).1⟩ y).val := by
  let n := Module.finrank ℝ E
  let : NeZero n := inferInstanceAs (NeZero (Module.finrank ℝ E))
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  let c := DifferentialGeometry.Geometry.Topology.standardModelCopy (I := 𝓘(ℝ, E)) (M := N)
    (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let m (t : ℝ) := Diffeomorph.pullbackMetricCross (g t) c.equiv.symm
  have hab : -((j : ℝ) + 1) < h := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have base := closed_original_native_ricciFlow hh j g hg
  have copy : RicciFlow.Geometry.Flow.IsRicciFlowOn m (Icc (-((j : ℝ) + 1)) h) :=
    RicciFlow.Pseudolocality.isRicciFlowOn_pullbackCross hab base c.equiv.symm
  let flow := base.mono hW
  let flow' := copy.mono hW
  let K := closed_original_kernel_on_subset hh j g hg hW
  let K' := isEvolvingHeatKernelOn_intervalHeatKernel m hconn flow'.metric_local_extension
  let ord := original_metricFlow_pullbackIsometry g c.equiv.symm hconn flow flow' K K'
  let support := closed_original_window_supportIsometry hh j g hg p hW hconn before
  let ψ := φ.mapFlowIsometry (support.trans ord.symm)
  have eq := closedOrdinary_regular_chart_worldline hconn left flow' K' ψ band y s t
  exact c.equiv.injective eq

end RicciFlow.VolumeDichotomy
