/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Integration.Measure.NormalBallVolume
import RicciFlow.Geometry.Metric.Family.CompactVolumeDomination

/-!
# Uniform actual slice volumes in terminal metric balls

The retained actual normal tube controls balls for the terminal metric. The
original local metric hypothesis bounds every slice measure by that terminal
volume on the entire original closed time slab.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One pair of constants bounds all slice volumes and all terminal-metric
balls, for every radius and all times of the original closed slab. -/
theorem NormalParametrixAtlas.exists_terminal_volume_bounds
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g Q J₀ J) {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) {T : ℝ} (hT : T ∈ J) (p : M) :
    ∃ C ≥ 0, ∃ V ≥ 0, ∀ s ∈ Icc a b,
      (sliceVolume g s univ).toReal ≤ V ∧
        ∀ r : ℝ, 0 < r → sliceVolume g s (riemannianBallOf (g T) p r) ≤
          ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  obtain ⟨i, w, hw, hwp⟩ := d.cover p
  have hp : (T, p) ∈ (d.tubes i).base := by
    rw [← hwp]
    exact d.tube_base i T hT w (d.core_subset i hw)
  obtain ⟨C₀, hC₀, hball⟩ := NormalChartTube.exists_ball_volume_bound (d.tubes i) hp
  obtain ⟨D, hD, hdom⟩ :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.exists_volume_dominating_constant
      (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) from hg)
      isCompact_Icc (g T)
  let μ := riemannianVolumeMeasure I M (g T)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g T)
  refine ⟨D * C₀, mul_nonneg hD hC₀, D * (μ univ).toReal,
    mul_nonneg hD ENNReal.toReal_nonneg, ?_⟩
  intro s hs
  have hm (S : Set M) : sliceVolume g s S ≤ ENNReal.ofReal D * μ S := by
    exact (hdom s hs) S
  constructor
  · have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) (hm univ)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] using h
  · intro r hr
    calc
      _ ≤ ENNReal.ofReal D * μ (riemannianBallOf (g T) p r) := hm _
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (C₀ * r ^ Module.finrank ℝ E) := by
        gcongr
        exact hball r hr
      _ = ENNReal.ofReal (D * C₀ * r ^ Module.finrank ℝ E) := by
        rw [← ENNReal.ofReal_mul hD, mul_assoc]

end HeatParametrix
