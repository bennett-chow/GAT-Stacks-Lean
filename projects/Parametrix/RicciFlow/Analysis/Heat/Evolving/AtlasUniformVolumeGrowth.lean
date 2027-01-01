/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Integration.Measure.NormalBallVolumeUniform
import RicciFlow.Geometry.Metric.Family.UniformVolumeDomination

/-! # Volume growth uniform in both times and all terminal poles -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One pair of constants controls every slice volume and every terminal
metric ball, uniformly in both closed-slab times, all poles and every radius. -/
theorem NormalParametrixAtlas.exists_uniform_terminal_volume_bounds
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g Q J₀ J) {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hKJ : Icc a b ⊆ J) :
    ∃ C ≥ 0, ∃ V ≥ 0, (∀ s ∈ Icc a b, (sliceVolume g s univ).toReal ≤ V) ∧
      ∀ s ∈ Icc a b, ∀ T ∈ Icc a b, ∀ p : M, ∀ r : ℝ, 0 < r →
        sliceVolume g s (riemannianBallOf (g T) p r) ≤
          ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  classical
  have hlocal : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) := hg
  obtain ⟨D, hD, hdom⟩ := hlocal.exists_mutual_volume_dominating_constant isCompact_Icc
  obtain ⟨V, hV, hvol⟩ := hlocal.exists_total_volume_bound isCompact_Icc
  let C (i : {i // i ∈ d.indices}) :=
    Icc a b ×ˢ ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier)
  have hC (i : {i // i ∈ d.indices}) : IsCompact (C i) :=
    isCompact_Icc.prod ((d.cores i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (d.cores i).center).mono (d.cores i).subset_target))
  have hCT (i : {i // i ∈ d.indices}) : C i ⊆ (d.tubes i).base := by
    rintro ⟨t, p⟩ ⟨ht, x, hx, rfl⟩
    exact d.tube_base i t (hKJ ht) x (d.core_subset i hx)
  have hb (i : {i // i ∈ d.indices}) :=
    NormalChartTube.exists_uniform_ball_volume_bound (d.tubes i) (hC i) (hCT i) hV
      (fun p hp => hvol p.1 hp.1)
  choose B hB hball using hb
  let C₀ := ∑ i, B i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hB i)
  refine ⟨D * C₀, mul_nonneg hD hC₀, V, hV, hvol, ?_⟩
  intro s hs T hT p r hr
  obtain ⟨i, x, hx, he⟩ := d.cover p
  have hpC : (T, p) ∈ C i := ⟨hT, x, hx, he⟩
  have hBi : B i ≤ C₀ := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  calc
    _ ≤ ENNReal.ofReal D * riemannianVolumeMeasure I M (g T) (riemannianBallOf (g T) p r) :=
      (hdom s hs T hT) _
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (B i * r ^ Module.finrank ℝ E) := by
      gcongr
      exact hball i (T, p) hpC r hr
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (C₀ * r ^ Module.finrank ℝ E) := by
      gcongr
    _ = ENNReal.ofReal (D * C₀ * r ^ Module.finrank ℝ E) := by
      rw [← ENNReal.ofReal_mul hD, mul_assoc]

end HeatParametrix
