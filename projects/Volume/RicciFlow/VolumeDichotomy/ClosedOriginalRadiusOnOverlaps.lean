/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientOverlapMovingPoints
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingCoordinateRadius

/-! # The physical curvature radius is consistent on native chart overlaps

We compare the actual two images of the same point on the common row. One
transition is evaluated at varying coordinates. The chart metric convergence
controls this error even for infinite limiting curvature radius.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

private theorem physical_edist_tendsto_of_local_pulled_metrics
    {d : ℕ} {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin d)) V]
    [IsManifold (𝓡 d) ∞ V] [T2Space V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) V) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (e : ℕ → V → N) (de : ∀ k, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e k))
    (conv : MetricCInfConvergenceOnCompacts (fun k => localPullMetric (G k) (e k) (de k)) g g)
    (p : V) (z : ℕ → V) (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun k => riemannianEDistOf (G k) (e k p) (e k (z k))) atTop (𝓝 0) := by
  classical
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) V
  obtain ⟨S, hS, hp, hc⟩ := exists_isOpen_mem_isCompact_closure p
  let U : Opens V := ⟨S, hS⟩
  let q : U := ⟨p, hp⟩
  let w (i : ℕ) : U := if hi : z i ∈ S then ⟨z i, hi⟩ else q
  have same : ∀ᶠ i in atTop, (w i).val = z i :=
    (hz.eventually (hS.mem_nhds hp)).mono fun i hi => by
      dsimp only [w]
      split
      · rfl
      · rename_i hni
        exact (hni hi).elim
  have hw : Tendsto w atTop (𝓝 q) :=
    tendsto_subtype_rng.mpr (hz.congr' (same.mono fun _ he => he.symm))
  let a := g.restrictOpen U
  have continuousDist := DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist a q
  have lim := (continuousDist.tendsto q).comp hw
  have dist0 : Tendsto (fun i => riemannianEDistOf a q (w i)) atTop (𝓝 0) := by
    change Tendsto (fun i => riemannianEDistOf a q (w i)) atTop (𝓝 (riemannianEDistOf a q q)) at lim
    rwa [riemannianEDistOf_self] at lim
  have upper := ENNReal.Tendsto.const_mul dist0 (Or.inr (by simp : ENNReal.ofReal 2 ≠ ⊤))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds (by simpa only [mul_zero] using upper) (.of_forall fun _ => bot_le)
  filter_upwards [conv.eventually_quadratic_bounds hc (ε := (2:ℝ)^2-1) (by norm_num), same]
    with i bound eqn
  let f := e i ∘ (Subtype.val : U → V)
  let hf := isLocalDiffeomorph_comp (de i) (isLocalDiffeomorph_subtype_val U)
  have est := edistOf_le_of_quad_of_localDiffeomorph a (G i) f hf (c := (2:ℝ)^2)
    (by norm_num) (fun u v => by
      have b := (bound u.val (subset_closure u.property) v).2
      have geom := localPullMetric_inner (G i) (e i) (de i) u.val v v
      rw [show 1+((2:ℝ)^2-1) = 2^2 by norm_num] at b
      dsimp only [f, Function.comp_apply, a]
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        DifferentialGeometry.Topology.Manifold.mfderiv_restrict_open (𝓡 d) 𝓘(ℝ, E) U
          (e i) (de i).contMDiff u]
      exact geom.ge.trans b) q (w i)
  simpa only [f, Function.comp_apply, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), eqn] using est

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At matching points of two native chart members, one common tail gives
the same limsup of the original physical radius, in either set of coordinates. -/
theorem original_radius_independent_on_strict_past_overlap (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    ∃ η : U → V, Continuous η ∧
      (∀ p : U, A.lim.toSpaceTime (p.val, ⟨t, ha⟩) = B.lim.toSpaceTime ((η p).val, ⟨t, hb⟩)) ∧
      ∃ o : ℕ, ∃ (htA : ∀ k, t ∈ (A.chart (k + o)).times)
      (htB : ∀ k, t ∈ (B.chart (k + o)).times) (φ : ℕ → U → V),
      let a (k : ℕ) (x : U) : N :=
        ((A.chart (k + o)).slice ⟨t, htA k⟩ (A.toCarrier (k + o) x.val)).val
      let b (k : ℕ) (y : V) : N :=
        ((B.chart (k + o)).slice ⟨t, htB k⟩ (B.toCarrier (k + o) y.val)).val
      let row i := toSolutionOn (P.metric (σ (i+o))) (closedPoleSlab (P.depth (σ (i+o))) h hh)
      (∀ k, b k ∘ φ k = a k) ∧ ∀ p : U,
        limsup (fun k => curvatureRadius (row k) (a k p) t) atTop =
        limsup (fun k => curvatureRadius (row k) (b k (η p)) t) atTop := by
  obtain ⟨η, cont, matchPt, o, htA, htB, φ, da, db, dφ, row, hm, hg, joint⟩ :=
    P.original_strict_past_overlap_maps_and_moving_points σ A B t ha hb U V S hS hU overlap
  refine ⟨η, cont, matchPt, o, htA, htB, φ, ?_⟩
  intro a b G
  refine ⟨fun k => (row k).1, ?_⟩
  intro p
  have atPoint : Tendsto (fun i => φ i p) atTop (𝓝 (η p)) :=
    (joint p).comp (tendsto_id.prodMk (tendsto_const_nhds (x := p)))
  have close := physical_edist_tendsto_of_local_pulled_metrics ((B.lim.metric t).restrictOpen V)
    (fun k => P.metric (σ (k+o)) t) b db hg (η p) (fun k => φ k p) atPoint
  symm
  apply P.original_radius_limsup_eq_of_edist_zero (fun k => σ (k+o)) (fun _ => t)
  exact close.congr fun k => congrArg (fun y => riemannianEDistOf (P.metric (σ (k+o)) t)
    (b k (η p)) y) (congrFun (row k).1 p)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
