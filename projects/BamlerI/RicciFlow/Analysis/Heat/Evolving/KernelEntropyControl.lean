/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelDensityControl
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyIntegrability
import RicciFlow.Analysis.Heat.Evolving.KernelVolumeGrowth
import RicciFlow.Analysis.Integration.GaussianEnvelopeTails
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-!
# Both original closed entropy-control conclusions

The exact density envelope supplies the entropy envelope. Actual normal-coordinate
volume bounds supply the ordered small-time tails for the same original kernel,
original evolving volume and original terminal metric balls.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open Pseudolocality

/-- Both exact original entropy-control fields for every original full kernel,
under the original local metric hypothesis in the explicit inner-product model. -/
theorem IsEvolvingHeatKernel.closedEntropyControl
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    ClosedEntropyControl g K a b := by
  intro T hT p
  let : PreconnectedSpace M := hK.preconnectedSpace (hT.1.trans_le hT.2)
  have hd := hK.closedDensityControl hg
  have henvelope := hd.entropy_envelope hT p
  refine ⟨henvelope, ?_⟩
  obtain ⟨B, hB, δ₀, hδ₀, henv⟩ := henvelope
  obtain ⟨C, hC, V, hV, hv⟩ := hg.exists_terminal_volume_bounds ⟨hT.1.le, hT.2⟩ p
  let : PseudoMetricSpace M := (g T).toPseudoMetricSpace
  have hdist (x y : M) : dist x y = (riemannianEDistOf (g T) x y).toReal := rfl
  have hball (r : ℝ) (hr : 0 < r) :
      riemannianBallOf (g T) p r = Metric.ball p r := by
    ext y
    change riemannianEDistOf (g T) p y < ENNReal.ofReal r ↔ dist y p < r
    rw [← (g T).toPseudoMetricSpace_edist p y, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]
  let F (τ : ℝ) (y : M) :=
    terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y
  have htime {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (min δ₀ (T - a))) :
      T - τ ∈ Icc a b :=
    ⟨by linarith [hτ.2.trans (min_le_right δ₀ (T - a))], by linarith [hT.2, hτ.1]⟩
  have ht := RicciFlow.Analysis.Integration.ordered_tails_of_gaussian_envelope
    (fun τ => sliceVolume g (T - τ)) F p (Module.finrank ℝ E) hC hV hB (by norm_num : 0 < (8 : ℝ))
    (fun τ _ => riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (T - τ)))
    (fun τ hτ => (hv (T - τ) (htime hτ)).1)
    (by
      intro τ hτ r hr
      rw [← hball r hr]
      exact (hv (T - τ) (htime hτ)).2 r hr)
    (by
      intro τ hτ
      exact (hK.classicalCore.continuous_terminal_entropy_density hT
        ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ p).aestronglyMeasurable)
    (by intro τ hτ y; simpa only [hdist, F] using henv τ hτ y)
  intro ε hε
  obtain ⟨A, hA, δ, hδ, htail⟩ := ht ε hε
  refine ⟨A, hA, min δ δ₀, lt_min hδ hδ₀, ?_⟩
  intro τ hτ
  have hτ' : τ ∈ Ioc (0 : ℝ) (min δ (min δ₀ (T - a))) := by
    simpa only [min_assoc] using hτ
  have h := (htail τ hτ').2
  rwa [← hball (A * Real.sqrt τ) (mul_pos hA (Real.sqrt_pos.mpr hτ.1))] at h

end RicciFlow.Analysis.Heat.Evolving
