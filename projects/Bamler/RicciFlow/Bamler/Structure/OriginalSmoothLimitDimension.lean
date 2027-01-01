/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SmoothLimitDimension
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Original physical dimension covers every strict-past smooth-limit slice -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- The original dimension covers the entire same strict-past smooth-limit slice. -/
theorem original_smoothSet_hasLocalDimension_and_slice_coverage
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : T ∈ Pinf.times) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {J : Set ℝ} {H : ℝ≥0} (C : Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (hS : Setting P C J H),
      let hI := hS.ordConnected_times
      let hIn := fun o => hS.nontrivial_times o (by
        cases o with
        | none => exact ⟨T, hTInf⟩
        | some k => exact ⟨T, (hT k).1⟩)
      let hc := hS.regularPartsCompatible'
      (∀ z ∈ smoothSet C J hI hIn hc, (z.time : ℝ) < T →
        Pinf.flow.HasLocalDimension z n) ∧
      ∀ t : ℝ, t < T →
        {z : Pinf.flow.regularPart | z.val ∈ smoothSet C J hI hIn hc ∧
          (z.val.time : ℝ) = t} ⊆
          range (SliceManifold.val : SliceManifold Pinf.flow t n → Pinf.flow.regularPart) := by
  intro sources domains P J H C hS hI hIn hc
  have hd : ∀ z ∈ smoothSet C J hI hIn hc, (z.time : ℝ) < T →
      Pinf.flow.HasLocalDimension z n := by
    intro z hz hzt
    exact hasLocalDimension_smoothSet_of_eventually C hS hI hIn hc n
      (Pinf.subset hTInf) (Eventually.of_forall fun k x hx =>
        hasLocalDimension_ricciFlowHeatKernelSupport_of_lt (hi k) (hS.leftOpen (some k))
          (hf k) (hK k) (hT k) (pole k) x hx) hz hzt
  refine ⟨hd, ?_⟩
  intro t htt z hz
  rcases hz with ⟨hz, rfl⟩
  exact SliceManifold.exists_val_eq_of_hasLocalDimension (hd z.val hz htt)

end RicciFlow.Bamler.Structure
