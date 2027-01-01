/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ActualFlowLimit
import RicciFlow.Pseudolocality.Compactness.VolumeCondition
import RicciFlow.Geometry.Flow.RicciFlow.Estimates.TerminalShi

/-! # Local flow compactness on one closed slab and one subsequence -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- A uniform curvature bound only on expanding terminal balls, together with
complete terminal metrics and a shared positive base injectivity bound, gives
a complete bounded flow limit. All derivative and local noncollapse inputs are
derived, and the same maps give convergence through the terminal endpoint. -/
theorem exists_complete_bounded_limit_of_expanding_curvature_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    {τ K0 j : ℝ} (hτ : 0 < τ) (hK0 : 0 < K0) (hj : 0 < j)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (hg : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-τ) 0))
    (hzero : ∀ i, g i 0 = (X.obj i).metric)
    (S : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hInj : ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (X.obj i).metric (hcomplete i) (X.obj i).basepoint)
    (hcurv : ∀ i, ∀ t ∈ Icc (-τ) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (S i),
        curvDerivNorm 0 (g i t) x ≤ K0) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I) (F : PointedRiemannianConvergenceMaps X P f),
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
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), φ k j hj z =
              F.map j z) ∧
            ∃ G : ℝ → SmoothRiemannianMetric I P.M,
              G 0 = P.metric ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
                (RealTimeInterval.closed (-(τ / 2)) 0 (by linarith))) ∧
              (∀ t ∈ Icc (-τ / 2) 0, RiemannianMetricComplete (G t)) ∧
              (∀ t ∈ Icc (-τ / 2) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ K0) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-τ / 2) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (g (f i) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  have hterminal : ∀ i, ∀ y ∈ riemannianBallOf (X.obj i).metric (X.obj i).basepoint (S i),
      Real.sqrt (Tensor0SBundle.normSq0S (X.obj i).metric y 4
        (metricRm04At (X.obj i).metric y)) ≤ K0 := by
    intro i y hy
    change riemannianEDistOf (X.obj i).metric (X.obj i).basepoint y <
      ENNReal.ofReal (S i) at hy
    have hclosed : y ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (S i) :=
      hy.le
    have hb := hcurv i 0 ⟨by linarith, le_rfl⟩ y hclosed
    rw [hzero i] at hb
    exact hb
  have hvol := local_compactness_volume_condition X.obj hcomplete hK0.le hj S hS hInj hterminal
  have hjets (k m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-τ / 2) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ((k + 1 : ℕ) : ℝ),
        curvDerivNorm m (g i t) x ≤ B := by
    refine ⟨RicciFlow.Geometry.Flow.terminalBallShiBound (Module.finrank ℝ E) m K0
      (4 * ((k + 1 : ℕ) : ℝ)) τ,
      RicciFlow.Geometry.Flow.terminalBallShiBound_nonneg _ _ hK0.le _ _, ?_⟩
    filter_upwards [hS.eventually_ge_atTop (4 * ((k + 1 : ℕ) : ℝ))] with i hi
    have hb := (hg i).curvature_derivatives_on_terminal_ball (by linarith : -τ < 0)
      hK0 (by positivity : 0 < 4 * ((k + 1 : ℕ) : ℝ)) (X.obj i).basepoint
      (by rw [hzero i]; exact (hcomplete i).closedEBall_isCompact _ _)
      (fun t ht y hy => by
        rw [hzero i] at hy
        exact hcurv i t ht y (hy.trans (ENNReal.ofReal_le_ofReal hi)))
    have htime : (-τ + 0) / 2 = -τ / 2 := by ring
    have hlen : 0 - -τ = τ := by ring
    have hrad : 4 * ((k + 1 : ℕ) : ℝ) / 4 = ((k + 1 : ℕ) : ℝ) := by ring
    simpa only [htime, hlen, hrad, hzero i] using hb m
  have hbound (k : ℕ) : ∀ᶠ i in atTop, ∀ t ∈ Icc (-τ / 2) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint ((k + 1 : ℕ) : ℝ),
        curvDerivNorm 0 (g i t) x ≤ K0 := by
    filter_upwards [hS.eventually_ge_atTop ((k + 1 : ℕ) : ℝ)] with i hi t ht x hx
    exact hcurv i t ⟨by linarith [ht.1], ht.2⟩ x
      (hx.trans (ENNReal.ofReal_le_ofReal hi))
  have heq : -(τ / 2) = -τ / 2 := by ring
  simpa only [heq] using exists_complete_bounded_limit_of_actual_flows X
    (fun R _ => Eventually.of_forall fun i => (hcomplete i).closedEBall_isCompact _ R)
    hvol (show 0 < τ / 2 by positivity) (show τ / 2 < τ by linarith)
    g hg hzero (by simpa only [heq] using hjets) (by simpa only [heq] using hbound)

end RicciFlow.Pseudolocality.Compactness
