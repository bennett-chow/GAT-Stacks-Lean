/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoefficientCommutatorRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Geometry.Metric.Family.Extension

/-!
# Continuity of coefficient operators on a locally smooth metric slab

The metric is extended only to prove continuity. Its values on the closed slab
are retained as bundled metrics, so all spatial operators agree there. The
scalar amplitudes keep their original full time derivatives.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- The actual zero-potential coefficient heat operator is continuous on a
closed locally smooth metric slab. No values of the metric outside the slab
are constrained. -/
theorem continuousOn_coefficientHeatOperator_of_locallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContinuousOn (coefficientHeatOperator g (fun _ _ => 0) f)
      (D ∩ {q | q.1 ∈ Icc a z}) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let U : Set (ℝ × (M × M)) := D ∩ {q | q.1 ∈ Ioo (a - ε) (z + ε)}
  have hU : IsOpen U := hD.inter (isOpen_Ioo.preimage continuous_fst)
  have hsubset : D ∩ {q : ℝ × (M × M) | q.1 ∈ Icc a z} ⊆ U := by
    intro q hq
    exact ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩
  have h := contMDiffOn_coefficientHeatOperator G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hU (fun _ hq => hq.2) (hf.mono inter_subset_left)
  apply (h.continuousOn.mono hsubset).congr
  intro q hq
  dsimp only [coefficientHeatOperator]
  rw [he q.1 hq.2]

/-- A smooth multiplier's actual heat commutator is continuous on the original
closed metric slab, including its two endpoints. -/
theorem continuousOn_coefficientHeatCommutator_of_locallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    {χ f : ℝ × (M × M) → ℝ}
    (hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ χ D)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContinuousOn (coefficientHeatCommutator g χ f) (D ∩ {q | q.1 ∈ Icc a z}) := by
  have hL1 := continuousOn_coefficientHeatOperator_of_locallySmooth g haz hg hD (hχ.mul hf)
  have hL2 := continuousOn_coefficientHeatOperator_of_locallySmooth g haz hg hD hf
  apply (hL1.sub ((hχ.continuousOn.mono inter_subset_left).mul hL2)).congr
  intro q hq
  have heq := coefficientHeatOperator_mul g (fun _ _ => 0)
    ((hχ.contMDiffAt (hD.mem_nhds hq.1)).of_le (by simp))
    ((hf.contMDiffAt (hD.mem_nhds hq.1)).of_le (by simp))
  exact eq_sub_of_add_eq' heq.symm

end General

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- The actual squared-distance phase commutator is continuous on a locally
smooth closed metric slab wherever its scalar inputs and phase are smooth. -/
theorem continuousOn_coefficientPhaseCommutator_of_locallySmooth
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    {χ f : ℝ × (M × M) → ℝ}
    (hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ χ D)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D) :
    ContinuousOn (coefficientPhaseCommutator g χ f) (D ∩ {q | q.1 ∈ Icc a z}) := by
  have hC1 := continuousOn_coefficientHeatCommutator_of_locallySmooth g haz hg hD hχ
    (contMDiffOn_const (c := (1 : ℝ)))
  have hCS := continuousOn_coefficientHeatCommutator_of_locallySmooth g haz hg hD hχ hS
  apply (((continuousOn_const (c := (1 / 4 : ℝ))).mul
    (((hS.continuousOn.mono inter_subset_left).mul hC1).sub hCS)).mul
      (hf.continuousOn.mono inter_subset_left)).congr
  intro q hq
  exact coefficientPhaseCommutator_eq g χ f q

end HeatParametrix
