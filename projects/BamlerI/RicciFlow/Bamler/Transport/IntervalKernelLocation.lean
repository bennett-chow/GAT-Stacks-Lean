/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.OrdinaryComparisonContinuous
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelMeasure
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Actual Ricci-flow kernel location on its original time domain

The local worldline estimate uses the SAME full-domain kernel, the original
source volume and the accepted continuous numerical coefficient. The local
Ricci cap produces its own nonnegative curvature parameter. Raw Ricci geometry
supplies the closed restriction and all analytic solution interfaces.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Flow
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original-source worldline location from raw actual Ricci geometry and its
same supplied interval kernel. Nonnegativity of `K` follows from the local cap. -/
theorem kernel_worldline_wasserstein_le_on [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : 0 < Module.finrank ℝ E) (hflow : IsRicciFlowOn g J) (hJ : OrdConnected J)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernelOn g J kernel)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hs : t₀ - r ^ 2 ∈ J) (ht : t₀ ∈ J) (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (g t₀) O y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (g s) y 2 (metricRicciAt (g s) y)) ≤ K / r ^ 2) :
    riemannianWassersteinOne (g (t₀ - r ^ 2))
      (conjugateKernelProbabilityOn g kernel hkernel hJ hs ht
        (sub_le_self t₀ (sq_nonneg r)) O)
      (Measure.dirac O).toProbabilityMeasure ≤
      ENNReal.ofReal (localKernelLocationConstant (Module.finrank ℝ E) α K * r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hlt : t₀ - r ^ 2 < t₀ := sub_lt_self _ (sq_pos_of_pos hr)
  have hsub : Icc (t₀ - r ^ 2) t₀ ⊆ J := hJ.out hs ht
  have hcenter : riemannianEDistOf (g t₀) O O < ENNReal.ofReal (α * r) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos hα hr)
  have hK : 0 ≤ K := by
    have h := (Real.sqrt_nonneg _).trans
      (hRic t₀ ⟨hlt.le, le_rfl⟩ O hcenter)
    simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos hr)).mp h
  let D := RealTimeInterval.closed (t₀ - r ^ 2) t₀ hlt.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : IsRicciFlowOn S.base.metric D.carrier := hflow.mono hsub
  have hS : IsSolutionOn S := hrestricted.isSolutionOn (uniqueDiffOn_Icc hlt)
  have hkc : IsEvolvingHeatKernel g (t₀ - r ^ 2) t₀ kernel :=
    hkernel _ _ hlt hsub
  rw [conjugateKernelProbabilityOn_eq_closed g kernel hkernel hJ hkc
    hs ht le_rfl (sub_le_self t₀ (sq_nonneg r)) le_rfl O]
  exact kernel_worldline_wasserstein_le S hS hr hα hK
    (fun _ h => h) (fun _ h => h) (hflow.metric_local_extension.mono hsub)
    O hRic kernel hkc

/-- One canonical original-domain kernel is chosen before every worldline,
positive scale, local spatial ratio and local curvature cap. -/
theorem canonical_kernel_worldline_location_on [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : 0 < Module.finrank ℝ E) (hJ : OrdConnected J) (hflow : IsRicciFlowOn g J) :
    letI : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
    let kernel := intervalHeatKernel g hJ hflow.metric_local_extension
    let hkernel := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension
    ∀ t₀ r α K : ℝ, 0 < r → 0 < α →
    ∀ (hs : t₀ - r ^ 2 ∈ J) (ht : t₀ ∈ J) (O : M),
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
        riemannianEDistOf (g t₀) O y < ENNReal.ofReal (α * r) →
          Real.sqrt (normSq0S (g s) y 2 (metricRicciAt (g s) y)) ≤ K / r ^ 2) →
      riemannianWassersteinOne (g (t₀ - r ^ 2))
        (conjugateKernelProbabilityOn g kernel hkernel hJ hs ht
          (sub_le_self t₀ (sq_nonneg r)) O)
        (Measure.dirac O).toProbabilityMeasure ≤
        ENNReal.ofReal (localKernelLocationConstant (Module.finrank ℝ E) α K * r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro t₀ r α K hr hα hs ht O hRic
  exact kernel_worldline_wasserstein_le_on hn hflow hJ
    (intervalHeatKernel g hJ hflow.metric_local_extension)
    (isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension)
    hr hα hs ht O hRic

end RicciFlow.Bamler.Transport
