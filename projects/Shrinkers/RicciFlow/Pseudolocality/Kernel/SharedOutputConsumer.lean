/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-! # Exact shared outputs used by the same-kernel contradiction -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Kernel
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Entropy DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Ricci-flow endpoint-extension hypothesis is exactly the metric
regularity required by the unchanged shared kernel producer. -/
theorem metricFamilyLocallySmoothOn_of_ricciFlow
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b)) :
    MetricFamilyLocallySmoothOn g a b := hg.metric_local_extension

omit [I.Boundaryless] [T2Space M] in
/-- The unchanged shared terminal density is exactly the actual metric-slice
Perelman density used by the local compactness and entropy proofs. -/
theorem terminalV_eq_slicePerelmanV {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : KernelFunction M) (p : M) (T t : ℝ) :
    terminalV S K p T t =
      slicePerelmanV (S.base.metric (T - t)) (terminalDensity K p T t) t := by
  exact (slicePerelmanV_eq_perelmanV (reverseFamily (flowG S) T)
    (terminalDensity K p T) t rfl).symm

variable [CompactSpace M]

omit [I.Boundaryless] in
/-- The supplied original shared outputs give exactly the initial-inclusive
Harnack sign and individual right-hand terminal boundary consumed by the closed
contradiction. This proves an adapter, not either shared producer. -/
theorem shared_outputs_harnack_and_terminal_boundary {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : KernelFunction M)
    {a T : ℝ} (hT : a < T) (hA : ClosedAnalyticOutputs S.base.metric K a T)
    (hR : ClosedRicciOutputs S K a T) (p : M) :
    (∀ s ∈ Ico a T, ∀ x,
      slicePerelmanV (S.base.metric s) (fun y => K p T y s) (T - s) x ≤ 0) ∧
    Tendsto (fun t => Real.sqrt t *
      terminalPotential (Module.finrank ℝ E) K p T t p) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro s hs x
    have hv := hR.harnack T ⟨hT, le_rfl⟩ p (T - s)
      ⟨sub_pos.mpr hs.2, sub_le_sub_left hs.1 T⟩ x
    have hd : terminalDensity K p T (T - s) = (fun y => K p T y s) := by
      funext y
      simp only [terminalDensity, sub_sub_cancel]
    rw [terminalV_eq_slicePerelmanV, hd] at hv
    simpa only [sub_sub_cancel] using hv
  · have hz := (hA.diagonal T ⟨hT, le_rfl⟩ p).2
    rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hT)] at hz
    exact hz

end RicciFlow.Pseudolocality.Kernel
