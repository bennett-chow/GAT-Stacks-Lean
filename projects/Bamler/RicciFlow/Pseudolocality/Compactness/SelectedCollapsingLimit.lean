/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedPointedSequence
import RicciFlow.Pseudolocality.Compactness.FlatFlowLimit
import RicciFlow.Pseudolocality.Compactness.InjectivityRescaledWindow
import RicciFlow.Analysis.Sequences.CollapsingScales

/-! # The complete flat limit of the actual injectivity-normalized selected sequence -/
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

/-- The actual collapsing selected sequence, rescaled by the inverse square
of its canonical base injectivity, has a complete flat limit on [-1,0].
The normalized source injectivity is exactly one and all maps, metrics and
convergence statements retain the same source sequence and subsequence. -/
theorem selected_collapsing_complete_flat_flow_limit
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
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} (𝓡 n))
        (F : PointedRiemannianConvergenceMaps X P f),
        (∃ C : MetricConvergenceData F,
          ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F.target n) ∧
        ∃ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          Monotone V ∧ (∀ x : P.M, ∃ k, x ∈ V k) ∧
          (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) ∧
          ∃ (φ : ∀ k j, N k ≤ j → V k → (X.obj (f j)).M)
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), φ k j hj z =
              F.map j z) ∧
            ∃ G : ℝ → SmoothRiemannianMetric (𝓡 n) P.M,
              G 0 = P.metric ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := (𝓡 n)) (M := P.M)
                (RealTimeInterval.closed (-1) 0 (by linarith))) ∧
              (∀ t ∈ Icc (-1) 0, RiemannianMetricComplete (G t)) ∧
              (∀ t ∈ Icc (-1) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x = 0) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-1) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (g (f i) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (by omega : n ≠ 0)⟩
  let X : PointedRiemannianSeq.{u, 0, 0} 𝓘(ℝ, E) :=
    ⟨fun i => { M := (s i).rescaledPointed.M
                basepoint := (s i).rescaledPointed.basepoint
                metric := scaleMetric ((r i) ^ 2)⁻¹
                  (inv_pos.mpr (sq_pos_of_pos (hr i))) (s i).rescaledPointed.metric }⟩
  let hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric :=
    fun i => ((s i).rescaledPointed_complete hα).scaleMetric _
      (inv_pos.mpr (sq_pos_of_pos (hr i)))
  let g0 := fun i => rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
  let g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (X.obj i).M :=
    fun i => rescaledMetricFamily (g0 i) ((r i) ^ 2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (hr i))) 0
  have hnorm (i : ℕ) : Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (X.obj i).metric (hcomplete i) (X.obj i).basepoint = 1 := by
    change Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (scaleMetric ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i)))
        (s i).rescaledPointed.metric) _ _ = 1
    rw [RicciFlow.Geometry.Exponential.intrinsicInjectivityRadiusOf_scaleMetric
      _ _ (s i).rescaledPointed.metric ((s i).rescaledPointed_complete hα)]
    rw [hInj i, Real.sqrt_inv, Real.sqrt_sq (hr i).le,
      ENNReal.ofReal_inv_of_pos (hr i)]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hr i)))
      ENNReal.ofReal_ne_top
  have hzero (i : ℕ) : g i 0 = (X.obj i).metric := by
    change scaleMetric ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i)))
      (g0 i (0 + 0 / ((r i) ^ 2)⁻¹)) =
      scaleMetric ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) (g0 i 0)
    rw [zero_div, add_zero]
  have hflow0 (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g0 i) (Icc (-(α / 2)) 0) := by
    convert ((s i).rescaled_cylinder hα).1 using 1
    simp only [neg_div]
  have hcyl (i : ℕ) := inverse_square_rescaled_window (g0 i) (τ := α / 2) (T := 2)
    (K := 4) (R := A i / 10) (hr i) (by linarith [hsmall i]) (s i).point (hflow0 i)
    (fun t ht => ((s i).rescaled_cylinder hα).2.1 t (by simpa only [neg_div] using ht))
    (fun x hx t ht => ((s i).rescaled_cylinder hα).2.2.2.2 x hx t
      (by simpa only [neg_div] using ht))
  have hflow (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-2) 0) :=
    (hcyl i).1
  have hcurv (i : ℕ) (t : ℝ) (ht : t ∈ Icc (-2) 0)
      (x : (X.obj i).M)
      (hx : x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint
        ((A i / 10) / r i)) : curvDerivNorm 0 (g i t) x ≤ 4 * r i ^ 2 := by
    have hx' : x ∈ riemannianClosedBallOf (g i 0) (s i).point ((A i / 10) / r i) := by
      rw [hzero i]
      exact hx
    exact (hcyl i).2.2.2.1 x hx' t ht
  obtain ⟨f, hf, P, F, hC, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hGsol, hGc, hflat, hconv⟩ :=
    exists_complete_flat_limit_of_expanding_curvature_balls X hcomplete
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
      g hflow hzero (fun i => (A i / 10) / r i)
      (RicciFlow.Analysis.Sequences.tendsto_radius_div_small_atTop _ _
        (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 10) hA) hr hr1)
      (fun i => by rw [hnorm i]; norm_num)
      (fun i => 4 * r i ^ 2)
      (RicciFlow.Analysis.Sequences.tendsto_curvature_coefficient_zero 4 hrzero) hcurv
  have htime : -(2 : ℝ) / 2 = -1 := by norm_num
  simp only [htime] at hGc hflat hconv
  have hGsol' : IsSolutionOn ({ base.metric := G } : SolutionOn (I := 𝓘(ℝ, E)) (M := P.M)
      (RealTimeInterval.closed (-1) 0 (by linarith))) := by
    apply isSolutionOn_timeRestrict hGsol
    · intro t ht
      change t ∈ Icc (-(2 / 2)) 0
      change t ∈ Icc (-1) 0 at ht
      constructor <;> linarith [ht.1, ht.2]
    · intro t ht
      change t ∈ Ioo (-(2 / 2)) 0
      change t ∈ Ioo (-1) 0 at ht
      constructor <;> linarith [ht.1, ht.2]
  exact ⟨hnorm, f, hf, P, F, hC, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hGsol', hGc, hflat, hconv⟩

end RicciFlow.Pseudolocality.Compactness
