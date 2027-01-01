/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedEntropyTails
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Integration.TruncatedIntegralLimit

/-!
# Whole-manifold weighted entropy from actual normal-coordinate limits

Local entropy limits on each retained normal tube combine with the original
ordered absolute tails. The same kernel and evolving measure satisfy the full
weighted law for signed measurable weights with only eventual boundedness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry HeatParametrix
open DifferentialGeometry.Geometry.Metric
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original whole-manifold weighted entropy law follows from the actual
retained atlas, original density control and original entropy tails. -/
theorem atlasKernel_weightedTerminalEntropyLaw
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {a b : ℝ} (hKJ : Icc a b ⊆ J) (hKJ₀ : Icc a b ⊆ J₀) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hd : ClosedDensityControl g K a b)
    (he : ClosedEntropyControl g K a b) : WeightedTerminalEntropyLaw g K a b := by
  intro T hT p w w₀ hw hb hl
  have hi := hK.eventually_integrable_terminal_entropy_mul hT p w hw hb
  refine ⟨hi, ?_⟩
  obtain ⟨i, v, hv, hvp⟩ := d.cover p
  have hp : (T, p) ∈ (d.tubes i).base := by
    rw [← hvp]
    exact d.tube_base i T (hKJ ⟨hT.1.le, hT.2⟩) v (d.core_subset i hv)
  apply RicciFlow.Analysis.Integration.tendsto_integral_of_truncated_limits
    (fun τ => sliceVolume g (T - τ)) _
    (fun A τ => riemannianClosedBallOf (g T) p (A * Real.sqrt τ))
    (fun A _ τ => (isClosed_riemannianClosedBallOf (g T) p (A * Real.sqrt τ)).measurableSet) hi
    (fun A => (∫ v : E in Metric.closedBall 0 A,
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) * w₀)
  · intro A hA
    exact normalBall_weighted_terminal_entropy_tendsto (d.tubes i) hp hJ₀ hg
      (hKJ₀ ⟨hT.1.le, hT.2⟩) hK hd hT w w₀ hw hb hl hA
  · exact RicciFlow.Analysis.Integration.tendsto_normalized_gaussian_entropy_closedBall.mul_const w₀
  · exact weighted_terminal_entropy_closedBall_tails hK he hT p w hw hb

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
