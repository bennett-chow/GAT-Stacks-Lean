/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalModelFromJointCharts

/-! # Finite joint-jet atlases from ordinary local spacetime convergence -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{v, uE, uH} (I := I)} {σ : ℕ → ℕ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A neighborhood at each chart center suffices, with the same row maps
for every chart. Smoothness through the two time endpoints is row-local.
No common extension past either endpoint is used. -/
theorem nonempty_joint_atlas_of_local_comparison
    (Φ : PointedCGHMaps X P σ) (G : ℝ → SmoothRiemannianMetric I P.M) (J : Set ℝ)
    (hloc : ∀ p : P.M, ∃ V : Set E, IsOpen V ∧ extChartAt I p p ∈ V ∧
      V ⊆ (extChartAt I p).target ∧
      (∃ N : ℕ, ∀ n ≥ N, ∀ i j z, z ∈ J ×ˢ V →
        ContDiffAt ℝ ∞ (fun w : ℝ × E => pointedComparisonGram Φ n w.1 p i j w.2) z) ∧
      ∀ i j, MapCInfConvergenceOnCompacts (J ×ˢ V)
        (fun n (w : ℝ × E) => pointedComparisonGram Φ n w.1 p i j w.2)
        (fun w : ℝ × E => chartGramOnE (G w.1) p i j w.2))
    (C : Set P.M) (hC : IsCompact C) : Nonempty (PointedJointJetAtlas Φ G J C) := by
  classical
  choose V hV hmem htarget hrow hlim using hloc
  choose r hr hrad using fun p => Metric.isOpen_iff.mp (hV p) _ (hmem p)
  let center (p : P.M) := extChartAt I p p
  let K (p : P.M) := Metric.closedBall (center p) (r p/2)
  let U (p : P.M) := (chartAt H p).source ∩ extChartAt I p ⁻¹' Metric.ball (center p) (r p/2)
  have hopen (p : P.M) : IsOpen (U p) := isOpen_extChartAt_preimage p Metric.isOpen_ball
  have hself (p : P.M) : p ∈ U p := ⟨mem_chart_source H p,Metric.mem_ball_self (half_pos (hr p))⟩
  obtain ⟨F,hF⟩ := hC.elim_finite_subcover U hopen fun p _ => mem_iUnion.mpr ⟨p,hself p⟩
  let e := (Fintype.equivFin (↥F)).symm
  let p (a : Fin (Fintype.card (↥F))) : P.M := (e a).val
  refine ⟨{
    size := Fintype.card (↥F)
    center := p
    coordOpen := fun a => V (p a)
    coordCompact := fun a => K (p a)
    isOpen := fun a => hV _
    target := fun a => htarget _
    isCompact := fun a => isCompact_closedBall _ _
    compact_subset := ?_
    covers := ?_
    source_smooth := fun a => hrow (p a)
    joint_convergence := fun a => hlim (p a) }⟩
  · intro a y hy
    apply hrad (p a)
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self (hr _)))
  · intro x hx
    obtain ⟨c,hc,hxU⟩ := mem_iUnion₂.mp (hF hx)
    let a := e.symm ⟨c,hc⟩
    have hp : p a = c := congrArg Subtype.val (e.apply_symm_apply ⟨c,hc⟩)
    apply mem_iUnion.mpr
    refine ⟨a,?_⟩
    rw [hp]
    exact ⟨extChartAt I c x,Metric.ball_subset_closedBall hxU.2,
      (extChartAt I c).left_inv (by simpa only [extChartAt_source] using hxU.1)⟩

end RicciFlow.VolumeDichotomy
