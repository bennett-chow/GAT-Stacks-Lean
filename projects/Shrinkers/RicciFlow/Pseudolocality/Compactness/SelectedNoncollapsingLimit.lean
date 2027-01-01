/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedPointedSequence
import RicciFlow.Pseudolocality.Compactness.NormalizedFlowLimit

/-! # The noncollapsing branch of the actual selected blowup sequence -/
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

/-- A shared positive base injectivity bound in the exact curvature-normalized
selected sequence produces the complete nonflat limit on [-alpha/4,0]. The
source metrics, selected points and common convergence maps are all retained. -/
theorem selected_noncollapsing_complete_flow_limit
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
    let X : PointedRiemannianSeq.{u, 0, 0} (𝓡 n) :=
      ⟨fun i => (s i).rescaledPointed⟩
    let g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (X.obj i).M :=
      fun i => rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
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
              curvDerivNorm 0 P.metric P.basepoint = 1 ∧
              IsSolutionOn ({ base.metric := G } : SolutionOn (I := (𝓡 n)) (M := P.M)
                (RealTimeInterval.closed (-α / 4) 0 (by linarith))) ∧
              (∀ t ∈ Icc (-α / 4) 0, RiemannianMetricComplete (G t)) ∧
              (∀ t ∈ Icc (-α / 4) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ 4) ∧
              ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
                  ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ i, ∀ t ∈ Icc (-α / 4) 0,
                    metricDerivNormSupOn K p
                      (localPullMetric (g (f i) t) (φ k (i) hi) (hφ k (i) hi))
                      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (by omega : n ≠ 0)⟩
  let X : PointedRiemannianSeq.{u, 0, 0} 𝓘(ℝ, E) := ⟨fun i => (s i).rescaledPointed⟩
  let g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (X.obj i).M :=
    fun i => rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
  have hflow (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-(α / 2)) 0) := by
    convert ((s i).rescaled_cylinder hα).1 using 1 <;> first | rfl | simp only [neg_div]
  have hcurv (i : ℕ) (t : ℝ) (ht : t ∈ Icc (-(α / 2)) 0)
      (x : (X.obj i).M)
      (hx : x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (A i / 10)) :
      curvDerivNorm 0 (g i t) x ≤ 4 := by
    exact ((s i).rescaled_cylinder hα).2.2.2.2 x hx t (by simpa only [neg_div] using ht)
  have hnorm (i : ℕ) : curvDerivNorm 0 (g i 0) (X.obj i).basepoint = 1 :=
    (s i).rescaledPointed_curvature hα
  obtain ⟨f, hf, P, F, hC, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hGnorm, hGsol, hGc, hGb, hconv⟩ :=
    exists_normalized_complete_limit_of_expanding_curvature_balls X
      (fun i => (s i).rescaledPointed_complete hα)
      (show 0 < α / 2 by positivity) (by norm_num : (0 : ℝ) < 4) hj
      g hflow (fun _ => rfl) (fun i => A i / 10)
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 10) hA)
      hInj hcurv hnorm
  have htime : -(α / 2) / 2 = -α / 4 := by ring
  simp only [htime] at hGc hGb hconv
  have hGsol' : IsSolutionOn ({ base.metric := G } : SolutionOn (I := 𝓘(ℝ, E)) (M := P.M)
      (RealTimeInterval.closed (-α / 4) 0 (by linarith))) := by
    apply isSolutionOn_timeRestrict hGsol
    · intro t ht
      change t ∈ Icc (-(α / 2 / 2)) 0
      change t ∈ Icc (-α / 4) 0 at ht
      constructor <;> linarith [ht.1, ht.2]
    · intro t ht
      change t ∈ Ioo (-(α / 2 / 2)) 0
      change t ∈ Ioo (-α / 4) 0 at ht
      constructor <;> linarith [ht.1, ht.2]
  exact ⟨f, hf, P, F, hC, hPc, hconn, htarget, V, N, hV, hmono, hcover,
    hsrc, φ, hφ, hmap, G, hG0, hGnorm, hGsol', hGc, hGb, hconv⟩

end RicciFlow.Pseudolocality.Compactness
