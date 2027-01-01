/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactLipschitzSpatial
import RicciFlow.Analysis.Sobolev.MovingGradientEnergy
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests

/-! # Closed-time continuity of compact weighted cutoff energy -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous signed coefficient times the actual gradient square of one compact
locally Lipschitz cutoff has a continuous moving-volume integral on the closed
time interval. Metric comparison is needed only on the cutoff support. -/
theorem continuousOn_compact_weighted_cutoff_energy
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L : ℝ} (hg : LocallySmoothOn g (Icc a b)) (hL : 0 < L)
    {w : M → ℝ}
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v) :
    ContinuousOn (fun t => ∫ x, u t x * (g t).inner x
      (gradientFun (g t) w x) (gradientFun (g t) w x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b) := by
  let T := Icc a b
  have hmap : Continuous (fun z : T × M => ((z.1 : ℝ), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have huc : Continuous (fun z : T × M => u z.1 z.2) :=
    hu.comp_continuous hmap (fun z => ⟨z.1.property, mem_univ z.2⟩)
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) α z.2 i j)
        (univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    ((DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
      g (Icc a b) hg.contMDiffOn α i j).continuousOn).comp
      hmap.continuousOn (fun z hz => ⟨z.1.property, hz.2⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hwc).exists_bound_of_continuousOn
    (hu.mono (prod_mono_right (subset_univ _)))
  have hφ : Continuous (Function.uncurry (fun (t : T) x => u t x)) := by
    exact huc.congr (fun _ => rfl)
  obtain ⟨_, hecont⟩ := Sobolev.continuous_integral_moving_gradient_energy q
    (fun t : T => g t) hgram hw hwc hφ hL (le_max_right B 0)
    (fun t x hx v => hlower t t.property x hx v)
    (fun t x hx v => hupper t t.property x hx v)
    (fun t x hx => (hB (t, x) ⟨t.property, hx⟩).trans (le_max_left B 0))
  exact continuousOn_iff_continuous_domRestrict.mpr hecont

end RicciFlow.Analysis.Parabolic
