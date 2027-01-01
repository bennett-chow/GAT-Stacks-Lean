/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.LocalFlowAdapter
import RicciFlow.Pseudolocality.Compactness.VolumeCondition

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

/-- The local pointed flow limit with its exact common-map laws, deriving
compact terminal balls and local noncollapse from completeness, base injectivity
and curvature on expanding terminal balls. -/
theorem exists_common_slab_local_flow_limit_of_base_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    {K j : ℝ} (hK : 0 ≤ K) (hj : 0 < j)
    (S : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hInj : ∀ i, ENNReal.ofReal j ≤ Geometry.Riemannian.intrinsicInjectivityRadiusOf
      (X.obj i).metric (hcomplete i) (X.obj i).basepoint)
    (hcurv : ∀ i, ∀ y ∈ riemannianBallOf (X.obj i).metric (X.obj i).basepoint (S i),
      Real.sqrt (Tensor0SBundle.normSq0S (X.obj i).metric y 4
        (metricRm04At (X.obj i).metric y)) ≤ K)
    {τ c : ℝ} (hc : 0 < c) (hcτ : c < τ)
    (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
    (h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n))
    (hball : ∀ k : ℕ, ∀ᶠ n in atTop,
      riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) ⊆ W k n)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := I) (M := W k n)
        (RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr ((hc).trans (hcτ)).le))))
    (hzero : ∀ k : ℕ, ∀ᶠ n in atTop, h k n 0 = (X.obj n).metric.restrictOpen (W k n))
    (hjets : ∀ k m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-c) 0, ∀ x : W k n,
        (x : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        curvDerivNorm m (h k n t) x ≤ B)
    (hcompat : ∀ k l : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c) 0,
      (h k n t).restrictOpenOfSubset (inf_le_left : W k n ⊓ W l n ≤ W k n) =
        (h l n t).restrictOpenOfSubset (inf_le_right : W k n ⊓ W l n ≤ W l n)) :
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
          ∃ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
            (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)),
            (∀ k j (hj : N k ≤ j) (z : V k), ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) =
              F.map j z) ∧
            ∃ Gloc : ∀ k : ℕ, ℝ → SmoothRiemannianMetric I (V k),
              (∀ k, Gloc k 0 = P.metric.restrictOpen (V k)) ∧
              (∀ k, IsSolutionOn ({ base.metric := Gloc k } : SolutionOn (I := I) (M := V k)
                (RealTimeInterval.closed (-c) 0 (neg_nonpos.mpr (hc).le)))) ∧
              (∀ k l, ∀ t ∈ Icc (-c) 0,
                (Gloc k t).restrictOpenOfSubset (inf_le_left : V k ⊓ V l ≤ V k) =
                  (Gloc l t).restrictOpenOfSubset (inf_le_right : V k ⊓ V l ≤ V l)) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-c) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (h k (f (i)) t) (φ k (i) hi) (hφ k (i) hi))
                      (Gloc k t) (P.metric.restrictOpen (V k)) < η := by
  apply exists_common_slab_pointed_local_flow_limit X
    (fun R _ => Eventually.of_forall fun i =>
      (hcomplete i).closedEBall_isCompact (X.obj i).basepoint R)
    (local_compactness_volume_condition X.obj hcomplete hK hj S hS hInj hcurv)
    hc hcτ W h hball hsol hzero hjets hcompat

end RicciFlow.Pseudolocality.Compactness
