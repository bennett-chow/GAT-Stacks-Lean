/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteHarnack
import RicciFlow.Analysis.Heat.Evolving.ConservativeAdjointKernel
import RicciFlow.Analysis.Integration.Measure.SmoothWeakPole

/-! # Continuity of the complete Perelman pairing -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B B₁ : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- One actual complete bounded-curvature Ricci flow produces a conservative
adjoint kernel with the exact diagonal boundary and Harnack sign. The public
inputs contain no kernel, derivative bound, cutoff or finite-volume hypothesis. -/
theorem exists_complete_conservative_adjoint_kernel
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    (hb : 0 < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc 0 b))
    (hcomplete : ∀ t ∈ Icc 0 b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc 0 b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    ∃ K : KernelFunction M, IsConservativeAdjointKernel g 0 b K ∧
      DiagonalBoundaryLaw (E := E) K 0 b ∧
      (∀ T ∈ Ioc 0 b, ∀ q : M, ∀ s ∈ Ico 0 T, ∀ x,
        slicePerelmanV (g s) (fun y => K q T y s) (T - s) x ≤ 0) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K,
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading, hdiag,
    hgauss⟩ := exists_canonical_complete_kernel_with_rough_gaussian p g hb hn
      hflow hcomplete hB hRm
  refine ⟨K, ?_, hdiag, ?_⟩
  · refine ⟨hKs, hpositive, ?_, fun s t has hst htb x => (hmass s t has hst htb x).1,
      hconserved, ?_⟩
    · intro s t has hst htb x y
      let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 b hb.le) :=
        { base.metric := g }
      have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hb)
      have hs : s ∈ Ioo 0 b := ⟨has, hst.trans_le htb⟩
      have hd := (heq ((t, x), (s, y)) ⟨has.le, hst, htb⟩).2.hasDerivAt
        (Icc_mem_nhds has hst)
      have hr := volumeRateWithin_eq_neg_scalar S hS hs hs y
      change volumeRateWithin g 0 b s y = -metricScalarAt (g s) y at hr
      simpa only [hr, sub_neg_eq_add, neg_mul, kernelUncurry] using hd
    · intro T hT x f hf hc
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
      apply RicciFlow.Analysis.Integration.Measure.tendsto_density_test_of_smooth_compact_pole
        (I := I) (fun s => riemannianVolumeMeasure I M (g s)) (fun s y => K x T y s) x
        ?_ ?_ hf (le_max_right C 0)
        (fun y => (hC y).trans (le_max_left _ _))
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨(hmass s T hs.1 hs.2 hT.2 x).1,
          fun y => (hpositive s T hs.1 hs.2 hT.2 x y).le,
          hconserved s T hs.1 hs.2 hT.2 x⟩
      · intro χ hχ hχc
        exact ((hweakEarlier χ hχ hχc).2.2 T hT.1 hT.2).tendsto_at x
  · intro T hT q s hs x
    exact canonical_complete_harnack_at_terminal q g K hn hflow hcomplete hB hRm
      hsm.continuousOn hdata hT hs x

end RicciFlow.Analysis.Heat.Evolving
