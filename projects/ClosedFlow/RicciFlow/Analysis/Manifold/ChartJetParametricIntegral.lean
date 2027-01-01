/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetIntegral

/-!
# Continuous actual finite jets of parameterized spatial integrals

A family of actual finite-smooth functions with jointly continuous observations
has actual finite-smooth integrals whose observations depend continuously on the
remaining topological parameter. All integrability and derivative commutations
come from the genuine compact-parameter integration theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  {Z : Type*} [TopologicalSpace Z]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual spatial integrals retain finite regularity and continuous actual
observations in every topological parameter, with genuine integrability and jet identities. -/
theorem finiteChartJetObservation_parametric_integral
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : Z → P → M → ℝ) (hf : ∀ z p, ContMDiff I 𝓘(ℝ, ℝ) m (f z p))
    (hc : Continuous (fun w : Z × P => finiteChartJetObservation K m (f w.1 w.2) (hf w.1 w.2))) :
    (∀ z x, Integrable (fun p => f z p x) μ) ∧
      (∀ z, Integrable (fun p => finiteChartJetObservation K m (f z p) (hf z p)) μ) ∧
      ∃ hV : ∀ z, ContMDiff I 𝓘(ℝ, ℝ) m (fun x => ∫ p, f z p x ∂μ),
        Continuous (fun z => finiteChartJetObservation K m (fun x => ∫ p, f z p x ∂μ) (hV z)) ∧
        ∀ z, finiteChartJetObservation K m (fun x => ∫ p, f z p x ∂μ) (hV z) =
          ∫ p, finiteChartJetObservation K m (f z p) (hf z p) ∂μ := by
  have hs (z : Z) := finiteChartJetObservation_integral K hcover m μ (f z) (hf z)
    (hc.comp (continuous_const.prodMk continuous_id))
  choose hV he using fun z => (hs z).2.2
  refine ⟨fun z => (hs z).1, fun z => (hs z).2.1, hV, ?_, he⟩
  have hi : Continuous (fun z => ∫ p, finiteChartJetObservation K m (f z p) (hf z p) ∂μ) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
      (fun _ p _ hp => (hp (mem_univ p)).elim)
  exact hi.congr (fun z => (he z).symm)

end ChartedSpace
