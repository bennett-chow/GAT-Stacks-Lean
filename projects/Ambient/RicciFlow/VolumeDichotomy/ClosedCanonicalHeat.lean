/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalSource
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingUnconditional

/-! # Native heat kernels of the exact recanonicalized closed sources

One actual kernel works on every compact subslab and is constructed from the
ordinary source solution, with no supplied heat-kernel or super-flow contract.
The source carrier is connected; ClosedSourceComponent provides the reduction
from an arbitrary compact source and inherits its blow-up subsequence.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace ClosedPoleSlabTail

/-- The actual kernel of the Q/2 source rescaling, on all compact subslabs. -/
def recanonicalHeatKernel
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    (h : ℝ) (hh : h ≤ 1 / 2) : KernelFunction N := by
  letI : CompactSpace N := ⟨B.closed⟩
  letI : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact heatKernelOverOfLocallySmooth (W.recanonicalMetric i) ordConnected_Icc
    (W.recanonicalNativeRicciFlowOn i hh).locallySmooth

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The compact heat-existence theorem discharges the full all-subslab
kernel hypothesis of the native closed-source metric-flow construction. -/
theorem recanonicalHeatKernel_spec
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    (h : ℝ) (hh : h ≤ 1 / 2) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    ∀ c ∈ Icc (-((n : ℝ) + 1)) h, ∀ d ∈ Icc (-((n : ℝ) + 1)) h, c ≤ d →
      IsEvolvingHeatKernel (W.recanonicalMetric i) c d (W.recanonicalHeatKernel i h hh) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (W.recanonicalMetric i)
    ordConnected_Icc (W.recanonicalNativeRicciFlowOn i hh).locallySmooth

/-- The real source transition kernel from the common positive terminal time. -/
def recanonicalPoleRowKernel
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    (h : ℝ) (hh : h ≤ 1 / 2) (s : ℝ) : Kernel N N := by
  letI : CompactSpace N := ⟨B.closed⟩
  exact timeKernel (sliceVolume (W.recanonicalMetric i)) (W.recanonicalHeatKernel i h hh) s h

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Unit mass is proved for every actual row on every earlier slice, at the
same terminal pole time used in the closed diagonal. -/
theorem recanonicalPoleRowKernel_markov
    (W : ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one) (i : ℕ)
    (h : ℝ) (hh : h ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (-((n : ℝ) + 1)) h) :
    IsMarkovKernel (W.recanonicalPoleRowKernel i h hh s) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  have hab := hs.1.trans hs.2
  have hK := W.recanonicalHeatKernel_spec i h hh (-((n : ℝ) + 1)) ⟨le_rfl, hab⟩
    h ⟨hab, le_rfl⟩ hab
  exact (isReproducingDensity_of_isEvolvingHeatKernel hK).isMarkovKernel_timeKernel hs
    ⟨hab, le_rfl⟩

end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy
