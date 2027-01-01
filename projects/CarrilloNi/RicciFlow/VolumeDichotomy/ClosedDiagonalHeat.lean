/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalSource
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import RicciFlow.Analysis.Heat.SmoothKernelContract
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Actual closed-source kernels at a positive terminal pole

The metric is the actual rescaled source flow. Its original regular time
interval supplies smooth extensions across the entire closed pole slab. The
compact evolving heat-kernel existence theorem therefore constructs the kernel;
heat-kernel existence and endpoint smoothness are not additional assumptions.
Local density convergence to the noncompact model remains a separate theorem.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ} {h : ℝ} {hh : 0 ≤ h}

namespace ClosedPoleSlabTail

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Native local smoothness across the shifted closed slab is derived from
the actual Ricci flow on its larger regular interval. -/
theorem metric_locallySmooth (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    MetricFamilyLocallySmoothOn (W.metric i) (-((n : ℝ) + 1)) h := by
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  have hS := parabolicSolution_isSolutionOn B.flow B.isSolution
    (closedPoleSourceTime B h (W.offset + i))
    (B.scale (W.offset + i)) (B.scale_pos (W.offset + i)) (W.time_mem i)
  have hsub : Icc (-((n : ℝ) + 1)) h ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 B.T B.T_pos)
        (closedPoleSourceTime B h (W.offset + i)) (B.scale (W.offset + i))
        (W.time_mem i)).regular := W.interior i
  apply MetricFamilyLocallySmoothOn.of_contMDiffOn
    (g := W.metric i) (hS.smoothMetric.metricCLMSection_contMDiffOn Subset.rfl)
  exact (((parabolicInterval _ _ _ _).regular_isOpen).prod isOpen_univ).mem_nhdsSet.mpr
    (prod_mono hsub Subset.rfl)

variable [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual closed-source heat kernel, chosen by compact kernel existence. -/
def heatKernel (W : ClosedPoleSlabTail B n h hh) (i : ℕ) : KernelFunction N := by
  letI : CompactSpace N := ⟨B.closed⟩
  letI : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact (exists_unique_evolving_heat_kernel (-((n : ℝ) + 1)) h
    (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (W.metric i)
    (W.metric_locallySmooth i)).choose

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The chosen kernel solves the actual evolving heat and adjoint equations,
is positive, stochastic, and satisfies reproduction on the whole closed slab. -/
theorem heatKernel_spec (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    IsEvolvingHeatKernel (W.metric i) (-((n : ℝ) + 1)) h (W.heatKernel i) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact (exists_unique_evolving_heat_kernel (-((n : ℝ) + 1)) h
    (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (W.metric i)
    (W.metric_locallySmooth i)).choose_spec.1

/-- The genuine spatial transition kernel at a slice and the common pole time. -/
def poleRowKernel (W : ClosedPoleSlabTail B n h hh) (i : ℕ) (s : ℝ) : Kernel N N := by
  letI : CompactSpace N := ⟨B.closed⟩
  exact timeKernel (sliceVolume (W.metric i)) (W.heatKernel i) s h

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- All pole rows of the constructed heat kernel are actual probability kernels. -/
theorem poleRowKernel_markov (W : ClosedPoleSlabTail B n h hh) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc (-((n : ℝ) + 1)) h) : IsMarkovKernel (W.poleRowKernel i s) := by
  let : CompactSpace N := ⟨B.closed⟩
  exact (isReproducingDensity_of_isEvolvingHeatKernel (W.heatKernel_spec i))
    |>.isMarkovKernel_timeKernel hs ⟨by have hn := Nat.cast_nonneg (α := ℝ) n; linarith, le_rfl⟩

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- At every strictly earlier time the row has the actual source Riemannian
volume density based at the original source point and common pole time `h`. -/
theorem poleRowKernel_density (W : ClosedPoleSlabTail B n h hh) (i : ℕ) {s : ℝ}
    (hslo : -((n : ℝ) + 1) ≤ s) (hs : s < h) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    W.poleRowKernel i s (B.point (W.offset + i)) =
      (sliceVolume (W.metric i) s).withDensity
        (fun y => ENNReal.ofReal (W.heatKernel i (B.point (W.offset + i)) h y s)) := by
  let : CompactSpace N := ⟨B.closed⟩
  rw [poleRowKernel, timeKernel_of_lt _ _ hs, densityKernel]
  -- This identity needs joint spatial measurability, supplied by the kernel theorem.
  exact Kernel.withDensity_apply _ (measurable_uncurry_ofReal
    ((isReproducingDensity_of_isEvolvingHeatKernel (W.heatKernel_spec i)).measurable
      s ⟨hslo, hs.le⟩ h ⟨by have hn := Nat.cast_nonneg (α := ℝ) n; linarith, le_rfl⟩ hs)) _

end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy
