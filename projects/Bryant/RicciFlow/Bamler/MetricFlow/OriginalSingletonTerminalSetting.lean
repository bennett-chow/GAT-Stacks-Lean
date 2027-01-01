/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.MetricFlow.SingletonTerminalReindex
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
/-! # The singleton-terminal setting of original Ricci flows
Original metrics and kernels supply source concentration, intrinsicness and
singleton terminal slices. Compact pair convergence yields one completed setting;
its point convergence is equivalent to the original after every index map.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- Construct the actual terminal setting and preserve and reflect point
convergence in the same reindexed correspondences, including terminal limits. -/
theorem exists_original_singleton_terminal_setting {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → Set ℝ} {g : ∀ k, ℝ → SmoothRiemannianMetric (𝓡 n) (M k)}
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k))
    (hleft : ∀ k, ∀ t ∈ D k, ∃ s ∈ D k, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (D k))
    (hK : ∀ k, IsEvolvingHeatKernelOn (g k) (D k) (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k) T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k) := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ C : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
        Setting P C' {T} (bamlerHn n) ∧
        ∀ (κ : ℕ → ℕ) (t : ∀ o, (P (Option.map κ o)).times)
          (x : ∀ o, (P (Option.map κ o)).flow.Slice (t o)),
          (C'.reindex (Option.map κ)).PointConvergesWithin t x {T} ↔
            (C.reindex (Option.map κ)).PointConvergesWithin t x ∅ := by
  intro sources domains P C hconv
  let tm : ∀ o, T ∈ (P o).times := fun o => match o with
    | none => hfull hTInf.1
    | some k => (hT k).1
  have hsingleSource (k : ℕ) : (sources k).HasSingletonSlice T :=
    MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
      (F := metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)) (hT k) (pole k)
  have hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, tm o⟩) := by
    intro o
    cases o with
    | none => exact hsingle.choose_spec
    | some k => exact (hsingleSource k).choose_spec
  have hintr (k : ℕ) : (sources k).flow.IsIntrinsic :=
    isIntrinsic_superRicciFlowHeatKernelPair (hi k) _ _ _ (hT k) (pole k)
  let C' := C.insertPoint T subset_rfl hTInf.1 tm hsub
  have hconv' : MetricFlowPair.ConvergesWithinOnCompacts P C' {T} := by
    simpa only [insert_empty_eq] using
      MetricFlowPair.ConvergesWithinOnCompacts.insertPoint P C T hTInf.1 tm hsub hconv
  refine ⟨C', ?_, ?_⟩
  · refine {
      ordConnected := by intro o; cases o with | none => exact hiInf | some k => exact hi k
      fullyDefined := by intro o; cases o with | none => exact hfull | some k => exact subset_rfl
      almostAlwaysIntrinsic := fun k => (hintr k).isAlmostAlwaysIntrinsic
      hConcentrated := ?_
      leftOpen := by intro o; cases o with | none => exact hleftInf | some k => exact hleft k
      ambient := rfl
      converges := hconv'
      terminal := ?_ }
    · intro o
      cases o with
      | none => exact hHInf
      | some k =>
        simpa only [finrank_euclideanSpace_fin] using
          (isHConcentrated_metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).restrictSupport
            ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
              (hT k) (pole k))
    · intro s hs
      have heq : s = T := hs.unique hTInf
      subst s
      refine ⟨mem_singleton _, ?_⟩
      intro o ho
      exact @isLengthSpace_of_subsingleton _ _ (hsub o)
  · intro κ t x
    have ht : (t none : ℝ) ≤ T := hTInf.2 (Pinf.subset (t none).2)
    simpa only [insert_empty_eq] using
      pointConvergesWithin_reindex_insertPoint_iff_of_le (J := ∅)
        C T hTInf.1 tm hsub (Option.map κ) t x ht
end Bamler.SmoothFlow
