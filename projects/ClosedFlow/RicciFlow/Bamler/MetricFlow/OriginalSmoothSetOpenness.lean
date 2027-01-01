/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSingletonTerminalSetting
import RicciFlow.Bamler.MetricFlow.SmoothSetOpenness
/-! # Openness for the original Ricci-flow smooth locus
The actual source geometry and compact pair convergence construct the singleton
terminal setting. Its point-convergence equivalence preserves the OLD smooth
locus, and the original atlas proves this locus is open below the terminal time.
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
/-- The actual original-source smooth locus is open strictly below the greatest time. -/
theorem isOpen_original_smoothSet_strictPast {n : ℕ} [NeZero n]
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
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P),
        IsOpen (smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}) := by
  intro sources domains P C hconv hI hIn hcompat
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hconv
  have hb : ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
      C'.PointConvergesWithin t x {T} ↔ C.PointConvergesWithin t x ∅ := by
    have hh := hiff id
    rw [Option.map_id] at hh
    exact hh
  have hs : smoothSet (P := P) C' {T} hI hIn hcompat =
      smoothSet (P := P) C ∅ hI hIn hcompat :=
    MetricFlow.SmoothConvergence.smoothSet_congr_pointConvergence (P := P)
      C' C hI hIn hcompat hb
  rw [← hs]
  exact isOpen_smoothSet_strictPast_of_setting C' hS hI hIn hcompat hTInf
end Bamler.SmoothFlow
