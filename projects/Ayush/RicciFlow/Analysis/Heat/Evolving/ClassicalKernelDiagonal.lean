/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Heat.Evolving.NormalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalPotential
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion

/-!
# The original normalized diagonal and potential boundary laws

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- The actual original normalized diagonal tends to one for a classical
core constructed from the exact local metric hypothesis. -/
theorem exists_classicalHeatKernelCore_with_normalized_diagonal
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ∃ K : KernelFunction M, IsClassicalHeatKernelCore g a z K ∧
      ∀ T ∈ Ioc a z, ∀ p : M,
        Tendsto (fun s => (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          K p T p s) (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG (fun _ _ => 0)
    contMDiffOn_const hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G (fun _ _ => 0) N a z
  have hc : IsClassicalHeatKernelCore g a z K :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  exact ⟨K, hc, fun T hT p => d.correctedKernel_normalized_diagonal basis (g a) G
    isOpen_Ioo isOpen_Ioo hG (fun _ _ => 0) contMDiffOn_const (by linarith)
    hKJ (Ioo_subset_Icc_self.trans hcollar) hT p⟩

/-- Every original core has the actual normalized diagonal limit, without
assuming any of the unproved density or entropy envelopes. -/
theorem IsClassicalHeatKernelCore.normalized_diagonal
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {T : ℝ} (hT : T ∈ Ioc a b) (p : M) :
    Tendsto (fun s => (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      K p T p s) (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
  obtain ⟨L, hL, hn⟩ := exists_classicalHeatKernelCore_with_normalized_diagonal g
    (hT.1.le.trans hT.2) hg
  apply (hn T hT p).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  congr 1
  exact (hL.unique hK (x := ((T, p), (s, p))) ⟨hs.1, hs.2, hT.2⟩).symm

/-- The original normalized terminal density tends to one on the spatial
diagonal through the exact original positive backward-time filter. -/
theorem IsClassicalHeatKernelCore.normalized_terminal_diagonal
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {T : ℝ} (hT : T ∈ Ioc a b) (p : M) :
    Tendsto (fun τ => Pseudolocality.normalizedTerminalDensity (Module.finrank ℝ E) K p T τ p)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 (1 : ℝ)) := by
  have ht : Tendsto (fun τ : ℝ => T - τ) (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝[Ico a T] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : Tendsto (fun τ : ℝ => T - τ) (𝓝 0) (𝓝 (T - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa only [sub_zero] using hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simpa only [Function.comp_def, sub_sub_cancel, Pseudolocality.normalizedTerminalDensity,
    Pseudolocality.terminalDensity] using (hK.normalized_diagonal hg hT p).comp ht

/-- Precisely the original DiagonalBoundaryLaw: the original potential and
its square-root-time multiple both tend to zero at the pole. -/
theorem IsClassicalHeatKernelCore.diagonalBoundaryLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.DiagonalBoundaryLaw (E := E) K a b :=
  Pseudolocality.diagonalBoundaryLaw_of_normalized K a b
    (fun _ hT p => hK.normalized_terminal_diagonal hg hT p)

/-- The exact original diagonal consumer law for every full kernel in the
inner-product model lane under the original local metric hypothesis. -/
theorem IsEvolvingHeatKernel.diagonalBoundaryLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Pseudolocality.DiagonalBoundaryLaw (E := E) K a b :=
  hK.classicalCore.diagonalBoundaryLaw hg

end RicciFlow.Analysis.Heat.Evolving
