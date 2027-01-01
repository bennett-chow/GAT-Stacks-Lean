/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Geometry.Compactness.LocalCurvatureBound
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction

/-!
# Flatness of the same closed pointed flow limit

Eventual curvature bounds tending to zero on expanding terminal balls give
actual zero curvature on every slice of the same closed pointed limit.
The finite source prefix is irrelevant; the closed temporal faces are retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Vanishing eventual source bounds on expanding terminal closed balls
force the actual same limit to be flat through both time faces. No flatness,
stationarity, entropy or convergence of curvature is an input. -/
theorem curvature_zero_of_expanding_bounds
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    {R B : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i t) x ≤ B i) :
    ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M, curvDerivNorm 0 (L.flow t) x = 0 := by
  have href (i : ℕ) : (L.metricConvergence.domain i).referenceMetric =
      (L.metricConvergence.domain i).limitMetric := by
    rw [L.canonical]
    rfl
  intro t ht x
  obtain ⟨k, hk⟩ := L.covers x
  let y : L.domain k := ⟨x, hk⟩
  let r : ℝ := (k + 1 : ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hcapture := L.maps.eventually_image_closed_ball_subset L.metricConvergence
    href L.complete L.space.basepoint (show 0 ≤ r / 2 by positivity)
    (by norm_num : (1 : ℝ) < 3 / 2)
  have hz : curvDerivNorm 0 ((L.flow t).restrictOpen (L.domain k)) y = 0 := by
    apply le_antisymm _ (Real.sqrt_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    have hb : ∀ z : L.domain k,
        curvDerivNorm 0 ((L.flow t).restrictOpen (L.domain k)) z ≤ ε := by
      apply RicciFlow.Geometry.Compactness.curvature_bound_of_eventual_local_pullback_convergence
        (fun i => (X.obj (L.subseq i)).M) (fun i => g (L.subseq i) t)
        ((L.flow t).restrictOpen (L.domain k)) (L.space.metric.restrictOpen (L.domain k))
        (L.tail k) (L.localMap k) (L.localDiffeomorph k)
        (fun A hA η hη => by
          obtain ⟨N, hN⟩ := L.converges k A hA 2 η hη
          exact ⟨N, fun i hi => let ⟨hNi, hh⟩ := hN i hi; ⟨hNi, hh t ht⟩⟩)
      filter_upwards [hcapture, L.strictMono.tendsto_atTop.eventually
        (hR.eventually_ge_atTop r), L.strictMono.tendsto_atTop.eventually
        (hB.eventually (gt_mem_nhds hε)), L.strictMono.tendsto_atTop.eventually hbound]
        with i hi hRi hBi hbi hNi z
      apply (hbi t ht (L.localMap k i hNi z) ?_).trans hBi.le
      rw [L.localMap_eq]
      have hzball : (z : L.space.M) ∈
          riemannianClosedBallOf L.space.metric L.space.basepoint (r / 2) := by
        have h := z.property
        change (z : L.space.M) ∈ (L.domain k : Set L.space.M) at h
        rw [L.domain_eq_ball] at h
        change riemannianEDistOf L.space.metric L.space.basepoint z <
          ENNReal.ofReal (r / 2) at h
        exact h.le
      have himg := hi.2 ⟨z, hzball, rfl⟩
      have hp : L.maps.map i L.space.basepoint = (X.obj (L.subseq i)).basepoint :=
        L.maps.basepoint_map i
      rw [hp] at himg
      exact himg.trans (ENNReal.ofReal_le_ofReal (by linarith))
    change curvDerivNorm 0 ((L.flow t).restrictOpen (L.domain k)) y ≤ 0 + ε
    simpa only [zero_add] using! hb y
  simpa only [curvDerivNorm_restrictOpen] using hz

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
