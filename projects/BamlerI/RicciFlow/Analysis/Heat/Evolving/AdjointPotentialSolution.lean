/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionODEBarrier

/-! # Later-volume mass of the actual closed kernel -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The supplied original adjoint terminal-data law is the actual potential
heat equation after reversing time, with potential minus the original volume rate. -/
theorem adjointEvolution_isPotentialHeatSolution
    (g : ℝ → SmoothRiemannianMetric I M) {K : KernelFunction M} {a b t : ℝ}
    (hA : Pseudolocality.AdjointTerminalDataLaw g K a b)
    (ht : t ∈ Ioc a b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsPotentialHeatSolution (fun r => g (-r))
      (fun r x => -volumeRateWithin g a b (-r) x) (-t) (-a) f
      (fun r x => Pseudolocality.adjointEvolution g K t f (-r) x) := by
  let u : ℝ → M → ℝ := fun r x => Pseudolocality.adjointEvolution g K t f (-r) x
  have hd := hA t ht f hf.continuous
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hd.1.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    intro p hp
    change (-p.1, p.2) ∈ Icc a t ×ˢ univ
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  · intro r hr
    exact (hd.2.2.2.2 hf).of_le (by decide) |>.comp_contMDiff
      ((contMDiff_const (c := -r)).prodMk contMDiff_id)
      (fun _ => ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, mem_univ _⟩)
  · intro r hr x
    have hr' : -r ∈ Ioo a t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hh := (hd.2.2.1 (-r) ⟨hr'.1.le, hr'.2⟩ x).hasDerivAt
      (Icc_mem_nhds hr'.1 hr'.2)
    convert hh.comp r (hasDerivAt_neg r) using 1
    · rfl
    · dsimp only [RicciFlow.Geometry.Operator.laplacianSubPotential, sliceLaplacian]
      ring
  · intro x
    simp [Pseudolocality.adjointEvolution]

end RicciFlow.Analysis.Heat.Evolving
