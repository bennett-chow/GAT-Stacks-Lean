/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Pseudolocality.Compactness.SelectedNoncollapsingLimit
import RicciFlow.Pseudolocality.Compactness.SelectedCollapsingLimit
import RicciFlow.Geometry.Exponential.PointedEuclideanLimit

/-! # The two complete selected blowup branches with their actual defects -/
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

/-- The noncollapsing branch retains complete convergence on the original
closed slab and terminal base curvature exactly one. -/
theorem exists_noncollapsing_selected_limit
    {n : ℕ} {a α : ℝ} (δ e A : ℕ → ℝ)
    (c : ∀ i, CompleteCounterexample.{u} n a (δ i) (e i))
    (s : ∀ i, SelectedCounterexample (c i) α (A i))
    (hn : 2 ≤ n) (hα : 0 < α) (hA : Tendsto A atTop atTop)
    {j : ℝ} (hj : 0 < j)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
      ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (s i).rescaledPointed.metric ((s i).rescaledPointed_complete hα)
      (s i).rescaledPointed.basepoint) :
    let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) := ⟨fun i => (s i).rescaledPointed⟩
    let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
      fun i => rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
    ∃ D : ClosedPointedFlowLimit X g (α / 4) (by positivity),
      curvDerivNorm 0 D.space.metric D.space.basepoint = 1 ∧
      ∀ t ∈ Icc (-α / 4) 0, ∀ x : D.space.M, curvDerivNorm 0 (D.flow t) x ≤ 4 := by
  obtain ⟨f, hf, P, F, ⟨C, hC⟩, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hnorm, hsol, hcomp, hbound, hconv⟩ :=
    selected_noncollapsing_complete_flow_limit δ e A c s hn hα hA hj hInj
  refine ⟨{
    subseq := f
    strictMono := hf
    space := P
    maps := F
    metricConvergence := C
    canonical := hC
    complete := hPc
    connected := hconn
    captures := htarget
    domain := V
    tail := N
    domain_eq_ball := hV
    monotone := hmono
    covers := hcover
    in_source := hsrc
    localMap := φ
    localDiffeomorph := hφ
    localMap_eq := hmap
    flow := G
    terminal := hG0
    solution := by
      apply isSolutionOn_timeRestrict hsol
      · intro t ht
        change t ∈ Icc (-α / 4) 0
        change t ∈ Icc (-(α / 4)) 0 at ht
        simpa only [neg_div] using ht
      · intro t ht
        change t ∈ Ioo (-α / 4) 0
        change t ∈ Ioo (-(α / 4)) 0 at ht
        simpa only [neg_div] using ht
    slice_complete := by simpa only [neg_div] using hcomp
    converges := by simpa only [neg_div] using hconv }, hnorm, hbound⟩

/-- The collapsing branch has actual source injectivity exactly one and a
complete flat limit on [-1,0] whose terminal metric is not globally Euclidean. -/
theorem exists_collapsing_selected_limit
    {n : ℕ} {a α : ℝ} (δ e A : ℕ → ℝ)
    (c : ∀ i, CompleteCounterexample.{u} n a (δ i) (e i))
    (s : ∀ i, SelectedCounterexample (c i) α (A i))
    (hn : 2 ≤ n) (hα : 0 < α) (hA : Tendsto A atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (hrzero : Tendsto r atTop (𝓝 0)) (hsmall : ∀ i, 4 * r i ^ 2 ≤ α)
    (hInj : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
      ∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (s i).rescaledPointed.metric ((s i).rescaledPointed_complete hα)
      (s i).rescaledPointed.basepoint = ENNReal.ofReal (r i)) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (by omega : n ≠ 0)⟩
    let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) :=
      ⟨fun i => { M := (s i).rescaledPointed.M
                  basepoint := (s i).rescaledPointed.basepoint
                  metric := scaleMetric ((r i) ^ 2)⁻¹
                    (inv_pos.mpr (sq_pos_of_pos (hr i))) (s i).rescaledPointed.metric }⟩
    let hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric :=
      fun i => ((s i).rescaledPointed_complete hα).scaleMetric _
        (inv_pos.mpr (sq_pos_of_pos (hr i)))
    let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
      fun i => rescaledMetricFamily
        (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
        ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) 0
    (∀ i, Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (X.obj i).metric (hcomplete i) (X.obj i).basepoint = 1) ∧
    ∃ D : ClosedPointedFlowLimit X g 1 (by norm_num),
      (∀ t ∈ Icc (-1) 0, ∀ x : D.space.M, curvDerivNorm 0 (D.flow t) x = 0) ∧
      ¬ ∃ Ψ : D.space.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
        Diffeomorph.pullbackMetricCross euclideanMetric Ψ = D.space.metric := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (by omega : n ≠ 0)⟩
  obtain ⟨hnorm, f, hf, P, F, ⟨C, hC⟩, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hsol, hcomp, hflat, hconv⟩ :=
    selected_collapsing_complete_flat_flow_limit δ e A c s hn hα hA r hr hr1 hrzero hsmall hInj
  have hne := RicciFlow.Geometry.Exponential.not_euclidean_limit_of_eventually_injectivity_le
    F C hC (fun i => ((s i).rescaledPointed_complete hα).scaleMetric _
      (inv_pos.mpr (sq_pos_of_pos (hr i)))) (B := 1)
      (Eventually.of_forall fun i => by rw [hnorm]; simp)
  refine ⟨hnorm, {
    subseq := f
    strictMono := hf
    space := P
    maps := F
    metricConvergence := C
    canonical := hC
    complete := hPc
    connected := hconn
    captures := htarget
    domain := V
    tail := N
    domain_eq_ball := hV
    monotone := hmono
    covers := hcover
    in_source := hsrc
    localMap := φ
    localDiffeomorph := hφ
    localMap_eq := hmap
    flow := G
    terminal := hG0
    solution := hsol
    slice_complete := hcomp
    converges := hconv }, hflat, hne⟩

end RicciFlow.Pseudolocality.Compactness
