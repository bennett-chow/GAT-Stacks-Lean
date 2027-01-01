/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedBlowupBranches
import RicciFlow.Analysis.Sequences.CollapseWindowSubsequence

/-! # The original selected curvature/injectivity blowup dichotomy -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Pseudolocality.Contradiction
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The exact Revision 48 finite-slab blowup dichotomy. The original selected
sequence has either a complete bounded limit with terminal base curvature one,
or an injectivity-one rescaling with a complete flat non-Euclidean terminal
limit. All maps and closed-window convergence are retained in one limit object. -/
theorem selected_curvature_injectivity_blowup_dichotomy
    {n : ℕ} {a α : ℝ} (δ e A : ℕ → ℝ)
    (c : ∀ i, CompleteCounterexample.{u} n a (δ i) (e i))
    (s : ∀ i, SelectedCounterexample (c i) α (A i))
    (hn : 2 ≤ n) (hα : 0 < α) (hA : Tendsto A atTop atTop) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
    (∃ σ : ℕ → ℕ, StrictMono σ ∧
    let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) := ⟨fun i => (s (σ i)).rescaledPointed⟩
    let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
      fun i => rescaledMetricFamily (c (σ i)).g (s (σ i)).Q (s (σ i)).Q_pos (s (σ i)).time
    ∃ D : ClosedPointedFlowLimit X g (α / 4) (by positivity),
      curvDerivNorm 0 D.space.metric D.space.basepoint = 1 ∧
      ∀ t ∈ Icc (-α / 4) 0, ∀ x : D.space.M, curvDerivNorm 0 (D.flow t) x ≤ 4) ∨
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i),
      (∀ i, r i ≤ 1) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ i, 4 * r i ^ 2 ≤ α) ∧
      (∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
        (s (σ i)).rescaledPointed.metric ((s (σ i)).rescaledPointed_complete hα)
        (s (σ i)).rescaledPointed.basepoint = ENNReal.ofReal (r i)) ∧
    let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) :=
      ⟨fun i => { M := (s (σ i)).rescaledPointed.M
                  basepoint := (s (σ i)).rescaledPointed.basepoint
                  metric := scaleMetric ((r i) ^ 2)⁻¹
                    (inv_pos.mpr (sq_pos_of_pos (hr i))) (s (σ i)).rescaledPointed.metric }⟩
    let hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric :=
      fun i => ((s (σ i)).rescaledPointed_complete hα).scaleMetric _
        (inv_pos.mpr (sq_pos_of_pos (hr i)))
    let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
      fun i => rescaledMetricFamily
        (rescaledMetricFamily (c (σ i)).g (s (σ i)).Q (s (σ i)).Q_pos (s (σ i)).time)
        ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0
    (∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (X.obj i).metric (hcomplete i) (X.obj i).basepoint = 1) ∧
    ∃ D : ClosedPointedFlowLimit X g 1 (by norm_num),
      (∀ t ∈ Icc (-1) 0, ∀ x : D.space.M, curvDerivNorm 0 (D.flow t) x = 0) ∧
      ¬ ∃ Ψ : D.space.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
        Diffeomorph.pullbackMetricCross euclideanMetric Ψ = D.space.metric) := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (by omega : n ≠ 0)⟩
  let q := fun i => Geometry.Riemannian.intrinsicInjectivityRadiusOf
    (s i).rescaledPointed.metric ((s i).rescaledPointed_complete hα)
    (s i).rescaledPointed.basepoint
  rcases RicciFlow.Analysis.Sequences.positive_lower_subsequence_or_tendsto_zero q with
    ⟨j, hj, σ, hσ, hnon⟩ | hzero
  · left
    refine ⟨σ, hσ, ?_⟩
    exact exists_noncollapsing_selected_limit (fun i => δ (σ i)) (fun i => e (σ i))
      (fun i => A (σ i)) (fun i => c (σ i)) (fun i => s (σ i)) hn hα
      (hA.comp hσ.tendsto_atTop) hj hnon
  · obtain ⟨σ, hσ, hr, hrzero⟩ :=
      RicciFlow.Analysis.Sequences.finite_collapsing_subsequence_for_fixed_window q
        (fun i => RicciFlow.Geometry.Exponential.intrinsicInjectivityRadiusOf_pos _ _ _) hzero hα
    let r := fun i => (q (σ i)).toReal
    have hp : ∀ i, 0 < r i := fun i => (hr i).2.1
    have h1 : ∀ i, r i ≤ 1 := fun i => (hr i).2.2.1
    have hs : ∀ i, 4 * r i ^ 2 ≤ α := fun i => (hr i).2.2.2.1
    have heq : ∀ i, q (σ i) = ENNReal.ofReal (r i) := fun i => (hr i).2.2.2.2.symm
    right
    refine ⟨σ, hσ, r, hp, h1, hrzero, hs, heq, ?_⟩
    exact exists_collapsing_selected_limit (fun i => δ (σ i)) (fun i => e (σ i))
      (fun i => A (σ i)) (fun i => c (σ i)) (fun i => s (σ i)) hn hα
      (hA.comp hσ.tendsto_atTop) r hp h1 hrzero hs heq

end RicciFlow.Pseudolocality.Compactness
