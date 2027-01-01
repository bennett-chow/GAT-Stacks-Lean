/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity
/-! # The original curvature-radius modulus in actual support charts
The source spatial-plus-time estimate keeps its original dimension and actual slice
distance. Time-independent support-chart worldlines identify the original spatial
points across the admitted window, retaining both orders and infinite radius values.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace Bamler.SmoothFlow
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- The actual original radius has the spatial-plus-time modulus in any support
chart, using its actual ambient slice distance and the original source dimension. -/
theorem original_support_chart_curvatureRadius_comparison
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hi : OrdConnected D.carrier) (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hreg : interior D.carrier ⊆ D.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M)
    (φ : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hi hf hK).conjugateHeatKernelOfGreatest hT
        pole)).flow.RegularChart)
    {a b : ℝ} (hab : a < b) (hw : Icc a b ⊆ φ.openTimes) (hbefore : b < T)
    (p q : φ.Carrier) (s t : Icc a b) :
    let δ := edist (φ.slice ⟨t, (hw t.2).1⟩ p) (φ.slice ⟨t, (hw t.2).1⟩ q) +
      ENNReal.ofReal (Real.sqrt (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|))
    curvatureRadius S (φ.slice ⟨t, (hw t.2).1⟩ p).val t ≤
        curvatureRadius S (φ.slice ⟨s, (hw s.2).1⟩ q).val s + δ ∧
      curvatureRadius S (φ.slice ⟨s, (hw s.2).1⟩ q).val s ≤
        curvatureRadius S (φ.slice ⟨t, (hw t.2).1⟩ p).val t + δ := by
  intro δ
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hi hab
    (fun t ht => φ.times_subset (hw ht).1)
  have he := original_support_worldline hi hleft hf hK hT pole φ hw hbefore q s t
  have hh := curvatureRadius_spacetime_comparison S hS hi hreg
    (φ.slice ⟨t, (hw t.2).1⟩ p).val (φ.slice ⟨t, (hw t.2).1⟩ q).val
    (φ.times_subset (hw s.2).1) (φ.times_subset (hw t.2).1)
  have hd : edist (φ.slice ⟨t, (hw t.2).1⟩ p) (φ.slice ⟨t, (hw t.2).1⟩ q) =
      riemannianEDistOf (S.base.metric (t : ℝ))
        (φ.slice ⟨t, (hw t.2).1⟩ p).val (φ.slice ⟨t, (hw t.2).1⟩ q).val := by
    rfl
  simpa only [δ, hd, finrank_euclideanSpace_fin, he] using hh
end Bamler.SmoothFlow
