/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ConnectedClosedCollar
import RicciFlow.Geometry.Metric.Family.ModelChange

/-! # A closed metric cap around a single regular point

The topological sheet is chosen at one stationary metric. Pulling back the
actual evolving product metric to that sheet gives a compact cap, without
global curvature, volume-rate, or completeness assumptions on the original.
-/

noncomputable section
open Set Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology

namespace BryantBlueprint
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

section Sheet
variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem induced_sheet_metric (g : SmoothRiemannianMetric I M)
    {j : N → M × ℝ} (hj : IsImmersion J (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (c : ℝ) (hΦ : ∀ x : U, j (Φ x).val = (x.val,c)) :
    Diffeomorph.pullbackMetricCross
      ((immersionInducedMetric (g.prod (euclideanMetric (E := ℝ))) hj).restrictOpen V) Φ =
      g.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner,SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have he : ContMDiff I J ∞ (fun x : U => (Φ x).val) :=
    contMDiff_subtype_val.comp Φ.contMDiff
  have h := immersionInducedMetric_prod_inner_of_comp_eq_const g
    (euclideanMetric (E := ℝ)) hj he (Subtype.val : U → M) c hΦ x v w
  have hd := mfderiv_comp x
    ((contMDiff_subtype_val (I := J) (U := V) (n := ∞)).mdifferentiableAt (by simp))
    (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [mfderiv_subtype_val] at hd
  change mfderiv I J (fun x : U => (Φ x).val) x = mfderiv I J Φ x at hd
  rw [hd,mfderiv_subtype_val] at h
  exact h

end Sheet

/-- A fixed smooth identification of a neighborhood with an open subset of a
closed cap whose entire metric family agrees with the original there. -/
structure LocalMetricCap {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
    (g : ℝ → SmoothRiemannianMetric I M)
    (a b : ℝ) (p : M) where
  N : Type u
  [topology : TopologicalSpace N]
  [charts : ChartedSpace H' N]
  [manifold : IsManifold J ∞ N]
  [hausdorff : T2Space N]
  [compact : CompactSpace N]
  [connected : ConnectedSpace N]
  metric : ℝ → SmoothRiemannianMetric J N
  locallySmooth : LocallySmoothOn metric (Icc a b)
  source : TopologicalSpace.Opens M
  target : TopologicalSpace.Opens N
  mem_source : p ∈ source
  core : Diffeomorph I J source target ∞
  pullback : ∀ r, Diffeomorph.pullbackMetricCross ((metric r).restrictOpen target) core =
    (g r).restrictOpen source

attribute [instance] LocalMetricCap.topology LocalMetricCap.charts LocalMetricCap.manifold
  LocalMetricCap.hausdorff LocalMetricCap.compact LocalMetricCap.connected

/-- Existence on a single slab of a local metric cap for any smooth metric
family around any point. The cap model can be any isomorphic Euclidean space. -/
theorem exists_localMetricCap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F)
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (p : M) :
    Nonempty (LocalMetricCap (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e)
      g a b p) := by
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let D := RealTimeInterval.closed a b hab.le
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨N,tN,cN,mN,t₂,compactN,connectedN,j,hj,_,_,_,_,U,V,c,hU,Φ,hΦ,_⟩ :=
    exists_connected_closed_metric_family_in_inner_product_model e
      (isCompact_singleton (x := p)) isPreconnected_singleton p rfl
      (fun _ => g a) (metricFamilySmoothOn_stationary (g a) D) (C := 0) le_rfl
      (fun _ _ _ _ => ⟨0,hasDerivWithinAt_const _ _ _,by simp⟩)
  let := tN
  let := cN
  let := mN
  let := t₂
  let := compactN
  let := connectedN
  let G := fun t => immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion
  exact ⟨{ N := N, metric := G, locallySmooth := locallySmoothOn_immersionInducedMetric_prod
              g hab hg hj.isImmersion, source := U, target := V, mem_source := hU rfl,
           core := Φ, pullback := fun r => induced_sheet_metric (g r) hj.isImmersion U V Φ c hΦ }⟩

end BryantBlueprint
