/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorContinuity
import RicciFlow.Geometry.Operator.GeneratorIntegral
import RicciFlow.Analysis.Manifold.ChartJetOrder

/-!
# Actual finite jets of the generator of an integral

The canonical scalar generator commutes with integration in the actual retained
finite chart norm, with a loss of exactly two input derivatives. Continuity and
integrability of the actual generator observations are derived.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

variable {P : Type*} [TopologicalSpace P]

/-- A fixed smooth scalar generator is continuous from actual Cm+2 observations
to actual Cm observations, for an arbitrary topological input parameter. -/
theorem continuous_scalarGenerator_observation
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) (hQ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Q)
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M) (m : ℕ)
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K (m + 2) (f p) (hf p))) :
    Continuous (fun p => finiteChartJetObservation K m (laplacianSubPotential g Q (f p))
      (contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) (hf p))) := by
  obtain ⟨hA, hAc⟩ := continuousOn_scalarGenerator_observation (fun _ : ℝ => g)
    (fun _ : ℝ => Q) (J := {(0 : ℝ)}) isCompact_singleton (convex_singleton _)
    (g.contMDiff.comp contMDiff_snd).contMDiffOn (hQ.comp contMDiff_snd).contMDiffOn
    K m univ f hf hc.continuousOn
  have hh := hAc.comp_continuous (continuous_const.prodMk continuous_id)
    (fun p : P => ⟨mem_singleton 0, mem_univ p⟩)
  apply hh.congr
  intro p
  exact finiteChartJetFamily_eq K m {(0 : ℝ)} _ (hA p) (mem_singleton 0)
    (contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) (hf p))

variable [CompactSpace P] [T2Space P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]

/-- The actual generator of the actual integral has precisely the integrated
actual generator jets. All pointwise and chart-valued integrability is proved. -/
theorem scalarGenerator_integral_and_jets
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) (hQ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Q)
    (m : ℕ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K (m + 2) (f p) (hf p))) :
    (∀ x, Integrable (fun p => laplacianSubPotential g Q (f p) x) μ) ∧
      Integrable (fun p => finiteChartJetObservation K m (laplacianSubPotential g Q (f p))
        (contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) (hf p))) μ ∧
      ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (fun x => ∫ p, f p x ∂μ),
        finiteChartJetObservation K m (laplacianSubPotential g Q (fun x => ∫ p, f p x ∂μ))
          (contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) hV) =
          ∫ p, finiteChartJetObservation K m (laplacianSubPotential g Q (f p))
            (contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) (hf p)) ∂μ := by
  let hA (p : P) := contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) (hf p)
  have hAc := continuous_scalarGenerator_observation g Q hQ K m f hf hc
  obtain ⟨hiA, hiAj, hW, hWj⟩ := finiteChartJetObservation_integral K hcover m μ
    (fun p => laplacianSubPotential g Q (f p)) hA hAc
  have hV := contMDiff_integral_of_finiteChartObservation K hcover (m + 2) μ f hf hc
  have hf2 (p : P) : ContMDiff I 𝓘(ℝ, ℝ) 2 (f p) := (hf p).of_le (by simp)
  have hc2 : Continuous (fun p => finiteChartJetObservation K 2 (f p) (hf2 p)) :=
    (finiteChartJetRestrict K (show 2 ≤ m + 2 by omega)).continuous.comp hc
  have he : laplacianSubPotential g Q (fun x => ∫ p, f p x ∂μ) =
      fun x => ∫ p, laplacianSubPotential g Q (f p) x ∂μ := by
    funext x
    exact (scalarGenerator_integral_of_finiteChartObservation K hcover g Q μ f hf2 hc2 x).2
  refine ⟨hiA, hiAj, hV, ?_⟩
  rw [finiteChartJetObservation_congr K m
    (contMDiff_laplacianSubPotential g m (hQ.of_le (by simp)) hV) hW he]
  exact hWj

end RicciFlow.Geometry.Operator
