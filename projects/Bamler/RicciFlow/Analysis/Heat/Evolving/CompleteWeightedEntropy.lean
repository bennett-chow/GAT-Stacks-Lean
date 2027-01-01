/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteEntropy
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Weighted entropy for the same canonical kernel at every terminal time -/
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
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- At each terminal time of the original closed slab, the same canonical
complete kernel satisfies absolute weighted-entropy integrability and the exact
n/2 pole limit. No replacement kernel survives the uniqueness identification. -/
theorem canonical_complete_weighted_entropy_limit
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    {T : ℝ} (hT : T ∈ Ioc a b)
    (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ B ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y, |w τ y| ≤ B)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀)) :
    (∀ τ ∈ Ioc (0 : ℝ) (T - a),
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (riemannianVolumeMeasure I M (g (T - τ)))) ∧
    Tendsto (fun τ => ∫ y, terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y * w τ y ∂riemannianVolumeMeasure I M (g (T - τ)))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * w₀)) := by
  have hsub : Icc a T ⊆ Icc a b := Icc_subset_Icc le_rfl hT.2
  apply canonical_complete_terminal_weighted_entropy p g K hT.1 hn
    (hflow.mono hsub) (fun t ht => hcomplete t (hsub ht)) hB
    (fun t ht x => hRm t (hsub ht) x)
    (hKc.mono (kernelDomain_mono le_rfl hT.2)) _ w w₀ hw hb hl
  intro f hf hc s has hsT
  obtain ⟨hsol, D, hD, hbound⟩ := hKd f hf hc s has (hsT.trans hT.2)
  refine ⟨hsol.restrict_terminal hT.2, D, hD, ?_⟩
  intro t ht x
  exact hbound t ⟨ht.1, ht.2.trans hT.2⟩ x

end RicciFlow.Analysis.Heat.Evolving
