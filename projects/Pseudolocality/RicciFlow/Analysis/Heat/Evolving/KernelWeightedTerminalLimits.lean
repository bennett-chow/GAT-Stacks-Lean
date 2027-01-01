/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedIdentities
import RicciFlow.Analysis.Heat.Evolving.KernelMovingTest
import RicciFlow.Analysis.Calculus.ClampedBackwardWeight

/-!
# Actual terminal limits for the weighted Perelman argument

The original moving-weight entropy and mass laws apply to the actual heat
weight and its actual Laplacian. Clamping only supplies a bounded measurable
weight beyond its valid initial face; near the terminal time it is unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- Every actual continuous closed-slab weight has the exact measurable,
bounded and pole-continuity properties needed by the original terminal laws. -/
theorem clamped_terminal_weight_conditions {a s T : ℝ} (hs : s ≤ T)
    {v : ℝ → M → ℝ} (hv : ContinuousOn (Function.uncurry v) (Icc s T ×ˢ univ)) (p : M) :
    (∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (fun y => v (max s (T - τ)) y)) ∧
    (∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |v (max s (T - τ)) y| ≤ C) ∧
    Tendsto (fun q : ℝ × M => v (max s (T - q.1)) q.2)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 (v T p)) := by
  have hc := continuousOn_clamped_backward_weight hs hv
  obtain ⟨C, hC, hb⟩ := bounded_clamped_backward_weight hs hv
  refine ⟨?_, ⟨C, hC, ?_⟩, ?_⟩
  · intro τ hτ
    exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hτ.1.le, mem_univ y⟩)).measurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hb τ hτ.1.le
  · have hh := (hc (0, p) ⟨by simp, mem_univ p⟩).mono
      (show Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M) ⊆ Ici 0 ×ˢ univ from
        fun _ hq => ⟨hq.1.1.le, hq.2⟩)
    simpa only [ContinuousWithinAt, sub_zero, max_eq_right hs] using hh

omit [I.Boundaryless] in
/-- The actual signed entropy pairing has the canonical terminal value for
every smooth heat weight; the original weighted entropy law is used exactly. -/
theorem entropyPairing_tendsto {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b T s₀ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hE : WeightedTerminalEntropyLaw g K a b) (hT : T ∈ Ioc a b)
    (hs : s₀ ∈ Ico a T) {φ : M → ℝ} (hφ : Continuous φ) (p : M) :
    Tendsto (entropyPairing g K p T s₀ φ) (𝓝[>] 0)
      (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * kernelEvolution g K s₀ φ T p)) := by
  have hv := (hK.solvesContinuousData s₀ ⟨hs.1, hs.2.trans_le hT.2⟩ φ hφ).continuous.mono
    (show Icc s₀ T ×ˢ (univ : Set M) ⊆ Icc s₀ b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans hT.2⟩, hq.2⟩)
  obtain ⟨hm, hb, hl⟩ := clamped_terminal_weight_conditions (a := a) hs.2.le hv p
  have hh := (hE T hT p (fun τ y => kernelEvolution g K s₀ φ (max s₀ (T - τ)) y)
    (kernelEvolution g K s₀ φ T p) hm hb hl).2
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hT.1)] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with τ hτ
  simp only [max_eq_right (show s₀ ≤ T - τ by linarith [hτ.2]), entropyPairing]

/-- The mixed term has a finite limit equal to the actual terminal Laplacian
of the same heat evolution. This is stronger than the bound needed for v. -/
theorem laplacianPairing_tendsto {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b T s₀ : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hT : T ∈ Ioc a b) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    Tendsto (laplacianPairing g K p T s₀ φ) (𝓝[>] 0)
      (𝓝 (sliceLaplacian g T (kernelEvolution g K s₀ φ T) p)) := by
  have hgm : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) := hg
  have hgs := hgm.contMDiffOn.mono
    (show Icc s₀ T ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
      fun _ hq => ⟨⟨hs.1.trans hq.1.1, hq.1.2.trans hT.2⟩, hq.2⟩)
  have hh := (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT.2⟩ φ hφ).mono
    (show Icc s₀ T ×ˢ (univ : Set M) ⊆ Icc s₀ b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans hT.2⟩, hq.2⟩)
  have hv := (contMDiffOn_laplacian_of_joint_metric_within_normed g hgs
    (u := kernelEvolution g K s₀ φ) hh).continuousOn
  obtain ⟨hm, hb, hl⟩ := clamped_terminal_weight_conditions (a := a) hs.2.le
    (v := fun r => sliceLaplacian g r (kernelEvolution g K s₀ φ r)) hv p
  have hlim := (hK.weightedTerminalMassLaw T hT p
    (fun τ => sliceLaplacian g (max s₀ (T - τ)) (kernelEvolution g K s₀ φ (max s₀ (T - τ))))
    (sliceLaplacian g T (kernelEvolution g K s₀ φ T) p) hm hb hl).2
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hT.1)] at hlim
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with τ hτ
  simp only [max_eq_right (show s₀ ≤ T - τ by linarith [hτ.2]), laplacianPairing]

omit [I.Boundaryless] in
/-- The actual entropy pairing is continuous through its oldest time face;
only the terminal zero-age face is left to the separate entropy limit. -/
theorem entropyPairing_continuousOn {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b T s₀ : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    ContinuousOn (entropyPairing g K p T s₀ φ) (Ioc 0 (T - s₀)) := by
  have hm : MapsTo (fun q : ℝ × M => (T - q.1, q.2))
      (Ico s₀ T ×ˢ univ) (Ioc 0 (T - a) ×ˢ univ) := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hs.1]⟩, hq.2⟩
  have hr : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (T - q.1, q.2)) (Ico s₀ T ×ˢ univ) :=
    (contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd
  have hf := ((terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp hr hm).continuousOn
  have hu := ((terminalDensity_contMDiffOn hK.smooth hT p).comp hr hm).continuousOn
  have hh := (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).continuousOn.mono
    (show Ico s₀ T ×ˢ (univ : Set M) ⊆ Icc s₀ b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.le.trans hT⟩, hq.2⟩)
  have hi := continuousOn_sliceVolume_integral hg
    (show Ico s₀ T ⊆ Icc a b from fun _ ht => ⟨hs.1.trans ht.1, ht.2.le.trans hT⟩)
    (v := fun r y => terminalPotential (Module.finrank ℝ E) K p T (T - r) y *
      terminalDensity K p T (T - r) y * kernelEvolution g K s₀ φ r y)
    ((hf.mul hu).mul hh)
  have hc := hi.comp (continuous_const.sub continuous_id).continuousOn
    (show MapsTo (fun τ : ℝ => T - τ) (Ioc 0 (T - s₀)) (Ico s₀ T) from
      fun _ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_sub_cancel, entropyPairing] using! hc

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
