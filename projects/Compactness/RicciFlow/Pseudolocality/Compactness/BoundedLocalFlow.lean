/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.LocalFlowAdapter
import RicciFlow.Pseudolocality.Compactness.LocalLimitCurvature
import RicciFlow.Pseudolocality.Compactness.GlueLimit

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

/-- Local source bounds produce a complete bounded global flow limit on one
closed slab, retaining the same terminal metric, exhaustion, pointed maps and
uniform spatial convergence through time zero. -/
theorem exists_complete_bounded_common_slab_flow_limit
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a))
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
    {K0 : ℝ}
    (hbound : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c) 0, ∀ x : W k n,
      (x : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      curvDerivNorm 0 (h k n t) x ≤ K0)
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
            ∃ G : ℝ → SmoothRiemannianMetric I P.M,
              G 0 = P.metric ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
                (RealTimeInterval.closed (-c) 0 (neg_nonpos.mpr hc.le))) ∧
              (∀ t ∈ Icc (-c) 0, RiemannianMetricComplete (G t)) ∧
              (∀ t ∈ Icc (-c) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ K0) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-c) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (h k (f (i)) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  obtain ⟨f, hf, P, F, ⟨C, hcanonical⟩, hcomplete, hconn, htarget,
    V, N, hV, hmono, hcover, hsrc, φ, hφ, hmap, g, hg0, hgsol, hgcompat, hconv⟩ :=
    exists_common_slab_pointed_local_flow_limit X hcompact hvol hc hcτ
      W h hball hsol hzero hjets hcompat
  have hlim (k : ℕ) : ∀ t ∈ Icc (-c) 0, ∀ x : V k, curvDerivNorm 0 (g k t) x ≤ K0 :=
    local_limit_curvature_bound hf F C hcanonical hcomplete (by positivity)
      (V k) (hV k) (W k) (h k) (g k) (N k) (φ k) (hφ k) (hmap k)
      (fun A hA ε hε => hconv k A hA 2 ε hε) (hbound k)
  obtain ⟨G, hGsol, hG0, hG, hGbound, hGcomplete⟩ :=
    exists_complete_solution_of_compatible_local_limits (neg_neg_of_pos hc)
      P.metric ⟨hcomplete.complete⟩ V hcover g hgsol hgcompat hg0 hlim
  refine ⟨f, hf, P, F, ⟨C, hcanonical⟩, hcomplete, hconn, htarget,
    V, N, hV, hmono, hcover, hsrc, φ, hφ, hmap,
    G, hG0, hGsol, hGcomplete, hGbound, ?_⟩
  intro k A hA p ε hε
  obtain ⟨i0, hi0⟩ := hconv k A hA p ε hε
  refine ⟨i0, fun i hi => ?_⟩
  obtain ⟨hNi, hb⟩ := hi0 i hi
  refine ⟨hNi, fun t ht => ?_⟩
  rw [hG k t ht]
  exact hb t ht

end RicciFlow.Pseudolocality.Compactness
