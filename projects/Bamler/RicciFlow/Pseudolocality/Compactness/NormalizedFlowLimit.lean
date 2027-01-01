/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ExpandingBallFlowLimit
import RicciFlow.Geometry.Compactness.PointedCurvatureIdentity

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

/-- The complete bounded limit retains the exact source terminal basepoint
curvature normalization, with all pointed maps and convergence data unchanged. -/
theorem exists_normalized_complete_limit_of_expanding_curvature_balls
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
        curvDerivNorm 0 (g i t) x ≤ K0)
    {C0 : ℝ} (hnorm : ∀ i, curvDerivNorm 0 (g i 0) (X.obj i).basepoint = C0) :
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
              curvDerivNorm 0 P.metric P.basepoint = C0 ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
                (RealTimeInterval.closed (-(τ / 2)) 0 (by linarith))) ∧
              (∀ t ∈ Icc (-τ / 2) 0, RiemannianMetricComplete (G t)) ∧
              (∀ t ∈ Icc (-τ / 2) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ K0) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-τ / 2) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (g (f i) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  obtain ⟨f, hf, P, F, hC, hPc, hconn, htarget,
    V, N, hV, hmono, hcover, hsrc, φ, hφ, hmap, G, hG0, hGsol, hGc, hGb, hconv⟩ :=
    exists_complete_bounded_limit_of_expanding_curvature_balls X hcomplete hτ hK0 hj
      g hg hzero S hS hInj hcurv
  have hbase : P.basepoint ∈ V 0 := by
    change P.basepoint ∈ (V 0 : Set P.M)
    rw [hV]
    change riemannianEDistOf P.metric P.basepoint P.basepoint < ENNReal.ofReal _
    rw [riemannianEDistOf_self]
    positivity
  have hnormlim : curvDerivNorm 0 (G 0) P.basepoint = C0 := by
    apply RicciFlow.Geometry.Compactness.terminal_base_curvature_eq_of_local_convergence
      F (V 0) hbase (N 0) (φ 0) (hφ 0) (hmap 0) (fun i => g i 0) (G 0)
    · intro ε hε
      obtain ⟨i0, hi0⟩ := hconv 0 {(⟨P.basepoint, hbase⟩ : V 0)} isCompact_singleton 2 ε hε
      refine ⟨i0, fun i hi => ?_⟩
      obtain ⟨hNi, hb⟩ := hi0 i hi
      exact ⟨hNi, hb 0 ⟨by linarith, le_rfl⟩⟩
    · exact Eventually.of_forall fun i => hnorm (f i)
  rw [hG0] at hnormlim
  exact ⟨f, hf, P, F, hC, hPc, hconn, htarget,
    V, N, hV, hmono, hcover, hsrc, φ, hφ, hmap,
    G, hG0, hnormlim, hGsol, hGc, hGb, hconv⟩

end RicciFlow.Pseudolocality.Compactness
