/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial
import RicciFlow.Geometry.RicciFlowSolution
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential

/-! # Spatial variation of the limiting original curvature radius

Bamler III, Lemma `Lem_tdrrm`(e), uses the spatial distance on each time
slice. On each precompact comparison patch, the limsup of the actual row
radii already obeys the intrinsic unit bound, including at infinite radii.
The estimates use exactly the embeddings that transfer compact kernel masses.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space N] [ConnectedSpace N] [CompactSpace N] in
/-- All distances on a relatively compact subdomain have one simultaneous
upper distortion bound on the original closed rows. -/
theorem RegularSliceComparison.eventually_edist_le_on_precompact
    {g : SmoothRiemannianMetric (𝓡 d) M} {p : M}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set M → ℝ}
    (c : RegularSliceComparison g p G ν m) (U : Opens c.domain)
    (hc : IsCompact (closure (U : Set c.domain))) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ i in atTop, ∀ x y : U,
      riemannianEDistOf (G (c.seq i)) (c.embed i x.val) (c.embed i y.val) ≤
        ENNReal.ofReal L * riemannianEDistOf ((g.restrictOpen c.domain).restrictOpen U) x y := by
  have hL0 : 0 < L := zero_lt_one.trans hL
  filter_upwards [c.metric.eventually_quadratic_bounds hc (ε := L ^ 2 - 1)
    (by nlinarith)] with i bound x y
  let f := c.embed i ∘ (Subtype.val : U → c.domain)
  have hf := isLocalDiffeomorph_comp (c.localDiffeo i) (isLocalDiffeomorph_subtype_val U)
  have distBound := edistOf_le_of_quad_of_localDiffeomorph
    ((g.restrictOpen c.domain).restrictOpen U)
    (G (c.seq i)) f hf (sq_pos_of_pos hL0) (fun z v => by
      have b := (bound z.val (subset_closure z.property) v).2
      have geom := localPullMetric_inner (G (c.seq i)) (c.embed i) (c.localDiffeo i) z.val v v
      rw [show 1 + (L ^ 2 - 1) = L ^ 2 by ring] at b
      dsimp only [f, Function.comp_apply]
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        DifferentialGeometry.Topology.Manifold.mfderiv_restrict_open (𝓡 d) 𝓘(ℝ, E) U
          (c.embed i) (c.localDiffeo i).contMDiff z]
      exact geom.ge.trans b) x y
  simpa only [f, Function.comp_apply, Real.sqrt_sq hL0.le] using distBound


/-- The radius limsup along these very comparison maps loses at most the
intrinsic slice distance. No convergence of the radius sequence is required. -/
theorem ClosedNoncollapsedLimitPresentation.original_chart_radius_limsup_le_add_edist
    [NeZero (Module.finrank ℝ E)] {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (s : ℝ) {g : SmoothRiemannianMetric (𝓡 d) M} {p : M} {m : Set M → ℝ}
    (c : RegularSliceComparison g p (fun i => P.metric i s) (P.sliceKernel s) m)
    (U : Opens c.domain) (hc : IsCompact (closure (U : Set c.domain))) (x y : U) :
    let S i := toSolutionOn (P.metric (c.seq i)) (closedPoleSlab (P.depth (c.seq i)) h hh)
    let R (z : U) := limsup (fun i => curvatureRadius (S i) (c.embed i z.val) s) atTop
    R x ≤ R y + riemannianEDistOf ((g.restrictOpen c.domain).restrictOpen U) x y := by
  intro S R
  let D := riemannianEDistOf ((g.restrictOpen c.domain).restrictOpen U) x y
  by_cases infinite : D = ⊤
  · change R x ≤ R y + D
    simp [infinite]
  have bound (L : ℝ) (hL : 1 < L) : R x ≤ R y + ENNReal.ofReal L * D := by
    apply tsub_le_iff_right.mp
    rw [show R x - ENNReal.ofReal L * D = limsup
      (fun i => curvatureRadius (S i) (c.embed i x.val) s - ENNReal.ofReal L * D) atTop from
      (ENNReal.limsup_sub_const _ _ _).symm]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [c.eventually_edist_le_on_precompact U hc hL] with i hi
    apply tsub_le_iff_right.mpr
    have changeCenter := curvatureRadius_le_add_riemannianEDistOf (S i)
      (c.embed i x.val) (c.embed i y.val) s
    exact changeCenter.trans (add_le_add le_rfl (hi x y))
  have conv : Tendsto (fun L : ℝ => R y + ENNReal.ofReal L * D) (𝓝[>] 1) (𝓝 (R y + D)) := by
    have tend : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 (ENNReal.ofReal 1)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have mul := ENNReal.Tendsto.mul_const (b := D) tend (Or.inr infinite)
    simpa only [ENNReal.ofReal_one, one_mul] using tendsto_const_nhds.add mul
  apply ge_of_tendsto conv
  filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ)) (a := 1)] with L hL
  exact bound L hL

end RicciFlow.VolumeDichotomy
