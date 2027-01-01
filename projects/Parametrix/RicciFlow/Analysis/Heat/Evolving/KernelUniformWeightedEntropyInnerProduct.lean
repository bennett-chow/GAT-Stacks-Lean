/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasUniformWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.KernelUniformDensityInnerProduct

/-! # Uniform weighted entropy under the original local metric hypothesis -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {Λ E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every full kernel has the weighted entropy limit uniformly over compact
terminal parameters and signed weight families with a common bound and pole
modulus, using its original evolving metric and volume measure. -/
theorem IsEvolvingHeatKernel.uniform_weighted_terminal_entropy_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) :
    ∀ η > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
      |(∫ y, terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
          terminalDensity K q.2 q.1 τ y * w i q τ y ∂sliceVolume g (q.1 - τ)) -
        (Module.finrank ℝ E : ℝ) / 2 * w₀ i q| < η := by
  by_cases hab : a < b
  · let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
    obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
    have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
      (fun _ _ => 0) contMDiffOn_const hcollar
    have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hKJ₀ : Icc a b ⊆ Ioo (a - ε) (b + ε) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hGopen : RicciFlow.Geometry.Metric.Family.LocallySmoothOn G
        (Ioo (a - ε) (b + ε)) := by
      intro q hq
      exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hq,
        fun z => (G z.1).inner z.2, hG, fun _ _ _ => rfl⟩
    have hGloc : MetricFamilyLocallySmoothOn G a b := hGopen.mono hKJ₀
    have hKG : IsEvolvingHeatKernel G a b K := hK.congr_metric (fun t ht => he t ht)
    have hwG := hw.congr_metric (fun q hq => he q.1 ⟨(hCab hq).1.1.le, (hCab hq).1.2⟩)
    have h := atlas_weighted_terminal_entropy_uniform (stdOrthonormalBasis ℝ E) G d
      isOpen_Ioo hGopen hKJ hKJ₀ hKG hGloc
      (hKG.uniformClosedDensityControl_innerProduct hGloc) hC hCab hwG
    intro η hη
    filter_upwards [h η hη,
      eventually_admissible_compact_terminal_gaps hC (fun q hq => (hCab hq).1.1)]
      with τ hτ hadm i q hq
    have htime : q.1 - τ ∈ Icc a b :=
      ⟨by linarith [(hadm q hq).2], by linarith [(hadm q hq).1, (hCab hq).1.2]⟩
    simpa only [sliceVolume, he (q.1 - τ) htime] using hτ i q hq
  · intro η _
    exact Eventually.of_forall (fun _ _ q hq =>
      (hab ((hCab hq).1.1.trans_le (hCab hq).1.2)).elim)

end RicciFlow.Analysis.Heat.Evolving
