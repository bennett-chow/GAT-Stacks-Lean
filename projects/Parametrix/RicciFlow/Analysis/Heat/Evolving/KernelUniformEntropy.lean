/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelUniformDensity
import RicciFlow.Analysis.Heat.Evolving.KernelUniformVolumeGrowth
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyIntegrability
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Analysis.Integration.UniformGaussianEnvelopeTails
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # Uniform entropy envelopes and ordered absolute tails for the actual kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
section Envelope
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The uniform normalized density envelope gives one actual entropy
envelope for all terminal times and poles on the original coefficient slab. -/
theorem Pseudolocality.UniformClosedDensityControl.uniform_entropy_envelope
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : UniformClosedDensityControl g K a b) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ T ∈ Ioc a b, ∀ p : M, ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)), ∀ y,
      |terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y| ≤
        C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (8 * τ)) +
            C * Real.sqrt τ := by
  obtain ⟨C, hC, δ, hδ, hd⟩ := h.1
  obtain ⟨B, hB, hb⟩ := exists_scalar_entropy_envelope (Module.finrank ℝ E) hC
  refine ⟨B, hB, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro T hT p τ hτ y
  have ht : τ ∈ Ioc (0 : ℝ) (min δ (T - a)) :=
    ⟨hτ.1, le_min ((le_min_iff.mp (le_min_iff.mp hτ.2).1).1) (le_min_iff.mp hτ.2).2⟩
  have ht1 : τ ∈ Ioc (0 : ℝ) 1 :=
    ⟨hτ.1, (le_min_iff.mp (le_min_iff.mp hτ.2).1).2⟩
  have he := hb τ ht1 (riemannianEDistOf (g T) p y).toReal
    (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y)
    (hd T hT p τ ht y).1.le (hd T hT p τ ht y).2
  rw [terminalPotential_eq_neg_log_normalized _ K p T hτ.1 y,
    terminalDensity_eq_prefactor_mul_normalized (Module.finrank ℝ E) K p T hτ.1 y]
  exact he

end Envelope

section Tails
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Ordered absolute entropy tails are uniform over all terminal times and
poles. The radius factor and gap cap are chosen before the terminal parameters,
and every larger radius factor satisfies the same estimate. -/
theorem IsEvolvingHeatKernel.uniform_entropy_tails
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    ∀ ε > 0, ∃ A₀ > 0, ∃ δ > 0,
      ∀ T ∈ Ioc a b, ∀ p : M, ∀ A ≥ A₀, ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)),
        Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
          terminalDensity K p T τ y) (sliceVolume g (T - τ)) ∧
        (∫ y in (riemannianBallOf (g T) p (A * Real.sqrt τ))ᶜ,
          |terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y|
            ∂sliceVolume g (T - τ)) ≤ ε := by
  intro ε hε
  by_cases hab : a < b
  · let : PreconnectedSpace M := hK.preconnectedSpace hab
    obtain ⟨B, hB, δ₀, hδ₀, henv⟩ :=
      (hK.uniformClosedDensityControl hg).uniform_entropy_envelope
    obtain ⟨C, hC, V, hV, hvol, hball⟩ := hg.exists_uniform_terminal_volume_bounds hab
    obtain ⟨A₀, hA₀, δ, hδ, hcut⟩ :=
      RicciFlow.Analysis.Integration.exists_uniform_gaussian_envelope_cutoffs
        (Module.finrank ℝ E) (C := C) (b - a) hV hB (by norm_num : 0 < (8 : ℝ)) hε
    refine ⟨A₀, hA₀, min δ δ₀, lt_min hδ hδ₀, ?_⟩
    intro T hT p A hA τ hτ
    have hτδ : τ ≤ δ := hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hτδ₀ : τ ≤ δ₀ := hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hτTa : τ ≤ T - a := hτ.2.trans (min_le_right _ _)
    have htime : T - τ ∈ Icc a b := ⟨by linarith, by linarith [hT.2, hτ.1]⟩
    let : PseudoMetricSpace M := (g T).toPseudoMetricSpace
    let : IsFiniteMeasure (sliceVolume g (T - τ)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (T - τ))
    have hdist (x y : M) : dist x y = (riemannianEDistOf (g T) x y).toReal := rfl
    have hballs (r : ℝ) (hr : 0 < r) : riemannianBallOf (g T) p r = Metric.ball p r := by
      ext y
      change riemannianEDistOf (g T) p y < ENNReal.ofReal r ↔ dist y p < r
      rw [← (g T).toPseudoMetricSpace_edist p y, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]
    let F (y : M) := terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y
    have hf := RicciFlow.Analysis.Integration.absolute_tail_le_of_gaussian_envelope
      (sliceVolume g (T - τ)) F p (Module.finrank ℝ E) hC hB (by norm_num : 0 < (8 : ℝ))
      hτ.1 (show τ ≤ b - a by linarith [hT.2]) (hA₀.le.trans hA)
      (hvol (T - τ) htime)
      (by intro r hr; rw [← hballs r hr]; exact hball (T - τ) htime T ⟨hT.1.le, hT.2⟩ p r hr)
      (hK.classicalCore.continuous_terminal_entropy_density hT ⟨hτ.1, hτTa⟩ p).aestronglyMeasurable
      (by intro y; simpa only [F, hdist] using henv T hT p τ ⟨hτ.1, le_min hτδ₀ hτTa⟩ y)
    refine ⟨hf.1, ?_⟩
    rw [hballs (A * Real.sqrt τ) (mul_pos (hA₀.trans_le hA) (Real.sqrt_pos.mpr hτ.1))]
    exact hf.2.trans (hcut A hA τ ⟨hτ.1, hτδ⟩).le
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro T hT
    exact (hab (hT.1.trans_le hT.2)).elim

end Tails
end RicciFlow.Analysis.Heat.Evolving
