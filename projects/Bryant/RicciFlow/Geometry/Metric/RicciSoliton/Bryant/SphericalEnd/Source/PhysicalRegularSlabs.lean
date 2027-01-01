/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentSequence
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling

/-! # Original smooth source slabs for the single tangent sequence

On a cofinal sequence of increasing rescaled time windows the actual compact
source metrics solve Ricci flow, the same rescaled fundamental kernel is valid
on every subwindow, and the pointed Nash floor holds at the chosen second pole.
-/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Topology ContDiff Manifold
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- The given smooth closed flow satisfies the original-source Ricci flow
equation on every strictly interior closed slab, including its two faces. -/
theorem ClosedFlowSource.isRicciFlowOn_regular_slab (S : ClosedFlowSource.{u})
    (a b : Ico 0 S.endTime) (ha : 0 < (a : ℝ)) (hab : a ≤ b) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.solution.family.metric (Icc (a : ℝ) b) := by
  refine ⟨S.metricFamilyLocallySmoothOn ha hab b.2.2, ?_⟩
  intro t ht x v w
  have hd := S.solves.equation ⟨t, ha.trans_le ht.1, ht.2.trans_lt b.2.2⟩ x v w
  simpa only [SolutionOn.family_metric, RicciAtFamily.toTensorField, SolutionOn.ricciAt,
    SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using
    hd.mono (show Icc (a : ℝ) b ⊆ Ico 0 S.endTime from
      fun _ hr => ⟨ha.le.trans hr.1, hr.2.trans_lt b.2.2⟩)

namespace PhysicalTangentSequence
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The original smooth metric in the spacetime units of the second blow-up. -/
abbrev physicalMetricFamily (R : PhysicalTangentSequence S Q) (n : ℕ) :=
  rescaledMetricFamily S.solution.family.metric (R.metricDilation n)
    (R.metricDilation_pos n) (R.physicalPoleTime n)

/-- Positive-time kernel and smooth Ricci flow on growing open-left time
intervals. One subsequence works for every fixed time depth. -/
theorem exists_growing_physical_kernel_slabs (R : PhysicalTangentSequence S Q) :
    ∃ (Y : ℝ) (k : ℕ → ℕ), StrictMono k ∧ ∀ j : ℕ,
      let n := k j
      let A := (j : ℝ) + 1
      let J := Ioc (-A) 0
      RicciFlow.Geometry.Flow.IsRicciFlowOn (R.physicalMetricFamily n) J ∧
        ∃ (a : Ico 0 S.endTime), 0 < (a : ℝ) ∧
          (a : ℝ) = (R.physicalPoleTime n : ℝ) - A / R.metricDilation n ∧
          ∃ K₀ : KernelFunction S.Space, IsEvolvingHeatKernel S.solution.family.metric a
            (R.physicalPoleTime n) K₀ ∧
          let K := rescaledKernel (Module.finrank ℝ (Euc 4)) K₀ (R.metricDilation n)
            (R.physicalPoleTime n)
          IsEvolvingHeatKernelOn (R.physicalMetricFamily n) J K ∧
          ∀ τ ∈ Ioc 0 A, -Y ≤ pointedNashEntropy (R.physicalMetricFamily n) K (-τ) 0
            ((S.coords (R.physicalPoleTime n)).symm (R.physicalPole n)) := by
  obtain ⟨Y, hY⟩ := R.exists_uniform_window_entropy
  have hj (j : ℕ) : 0 < (j : ℝ) + 1 := by positivity
  obtain ⟨k, hk, hkY⟩ := Filter.extraction_forall_of_eventually fun j => hY _ (hj j)
  refine ⟨Y, k, hk, ?_⟩
  intro j
  let n := k j
  let b := R.physicalPoleTime n
  let c := R.metricDilation n
  let A := (j : ℝ) + 1
  obtain ⟨a, ha, hab, K, hK, _, hfloor⟩ := hkY j
  have hpos : 0 < c := R.metricDilation_pos n
  have hA : 0 < A := hj j
  have hab' : (a : ℝ) < b := by
    change (a : ℝ) = (b : ℝ) - A / c at hab
    rw [hab]
    exact sub_lt_self _ (div_pos hA hpos)
  have hs : Ioc (-A) 0 ⊆ (fun s : ℝ => (b : ℝ) + s / c) ⁻¹' Icc (a : ℝ) b := by
    intro s h
    change (a : ℝ) ≤ (b : ℝ) + s / c ∧ (b : ℝ) + s / c ≤ b
    constructor
    · change (a : ℝ) = (b : ℝ) - A / c at hab
      rw [hab, sub_eq_add_neg, ← neg_div]
      exact add_le_add_right (div_le_div_of_nonneg_right h.1.le hpos.le) _
    · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h.2 hpos.le)
  let hg := S.isRicciFlowOn_regular_slab a b ha hab'.le
  have hres := hg.parabolic c hpos b
  refine ⟨⟨hres.metric_local_extension.mono hs, fun t ht x v w =>
    (hres.equation t (hs ht) x v w).mono hs⟩, ?_⟩
  have hKi : IsEvolvingHeatKernelOn S.solution.family.metric (Icc (a : ℝ) b) K := by
    intro s t hst hsub
    exact hK.restrict hg.metric_local_extension (hsub (left_mem_Icc.mpr hst.le)).1 hst
      (hsub (right_mem_Icc.mpr hst.le)).2
  exact ⟨a, ha, hab, K, hK,
    (hKi.parabolic_rescale hg.metric_local_extension c hpos b).mono hs, hfloor⟩

/-- Positive-time kernel and smooth Ricci flow on growing open-left time
intervals. One subsequence works for every fixed time depth. -/
theorem exists_growing_regular_slabs (R : PhysicalTangentSequence S Q) :
    ∃ (Y : ℝ) (k : ℕ → ℕ), StrictMono k ∧ ∀ j : ℕ,
      let n := k j
      let A := (j : ℝ) + 1
      let J := Ioc (-A) 0
      RicciFlow.Geometry.Flow.IsRicciFlowOn (R.physicalMetricFamily n) J ∧
        ∃ K : KernelFunction S.Space, IsEvolvingHeatKernelOn (R.physicalMetricFamily n) J K ∧
          ∀ τ ∈ Ioc 0 A, -Y ≤ pointedNashEntropy (R.physicalMetricFamily n) K (-τ) 0
            ((S.coords (R.physicalPoleTime n)).symm (R.physicalPole n)) := by
  obtain ⟨Y, k, hk, hslab⟩ := R.exists_growing_physical_kernel_slabs
  refine ⟨Y, k, hk, ?_⟩
  intro j
  obtain ⟨hg, a, _, _, K, _, hK, hfloor⟩ := hslab j
  exact ⟨hg, _, hK, hfloor⟩

end PhysicalTangentSequence
end BryantBlueprint
