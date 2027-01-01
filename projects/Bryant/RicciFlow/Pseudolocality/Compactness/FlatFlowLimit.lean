/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ExpandingBallFlowLimit
import RicciFlow.Pseudolocality.Compactness.VanishingLimitCurvature
import Mathlib.Topology.Order.LiminfLimsup

/-! # Complete flat limits of actual flows with vanishing local curvature bounds -/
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

/-- Curvature bounds tending to zero on expanding terminal balls produce a
complete flat flow limit. A common upper bound is derived from convergence,
and the flatness conclusion follows through the same actual pointed maps. -/
theorem exists_complete_flat_limit_of_expanding_curvature_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    {τ j : ℝ} (hτ : 0 < τ) (hj : 0 < j)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (hg : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-τ) 0))
    (hzero : ∀ i, g i 0 = (X.obj i).metric)
    (S : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hInj : ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (X.obj i).metric (hcomplete i) (X.obj i).basepoint)
    (K : ℕ → ℝ) (hK : Tendsto K atTop (𝓝 0))
    (hcurv : ∀ i, ∀ t ∈ Icc (-τ) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (S i),
        curvDerivNorm 0 (g i t) x ≤ K i) :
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
              (∀ t ∈ Icc (-τ / 2) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x = 0) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-τ / 2) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (g (f i) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  obtain ⟨B, hB⟩ := hK.bddAbove_range
  have hupper (i : ℕ) : K i ≤ max B 1 := (hB (mem_range_self i)).trans (le_max_left _ _)
  obtain ⟨f, hf, P, F, hC, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hGsol, hGc, _, hconv⟩ :=
    exists_complete_bounded_limit_of_expanding_curvature_balls X hcomplete hτ
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right B 1)) hj
      g hg hzero S hS hInj (fun i t ht x hx => (hcurv i t ht x hx).trans (hupper i))
  obtain ⟨C, hcanonical⟩ := hC
  have hflat : ∀ t ∈ Icc (-τ / 2) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x = 0 := by
    intro t ht x
    obtain ⟨k, hx⟩ := hcover x
    have hh := local_limit_curvature_zero hf F C hcanonical hPc
      (by positivity : 0 < ((k + 1 : ℕ) : ℝ)) (V k) (hV k)
      g (fun t => (G t).restrictOpen (V k)) (N k) (φ k) (hφ k) (hmap k)
      (fun A hA ε hε => hconv k A hA 2 ε hε) S K hS hK
      (fun i t ht x hx => hcurv i t ⟨by linarith [ht.1], ht.2⟩ x hx)
      t ht (⟨x, hx⟩ : V k)
    simpa only [curvDerivNorm_restrictOpen] using hh
  exact ⟨f, hf, P, F, ⟨C, hcanonical⟩, hPc, hconn, htarget, V, N, hV, hmono,
    hcover, hsrc, φ, hφ, hmap, G, hG0, hGsol, hGc, hflat, hconv⟩

end RicciFlow.Pseudolocality.Compactness
