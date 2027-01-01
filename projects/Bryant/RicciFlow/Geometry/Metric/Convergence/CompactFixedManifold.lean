/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.CompactGlobalGauge

/-! # Compactness on one fixed smooth manifold up to global changes of gauge -/
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open PDE.RicciFlow.Perelman.KappaSolutions
universe u a b
variable {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    {H : Type b} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]

/-- The intrinsic pointed sequence of the given metrics on their original manifold. -/
def fixedPointedMetricSequence (g : ℕ → SmoothRiemannianMetric I M) (p : M) :
    PointedRiemannianSeq.{u, a, b} (I := I) where
  obj i := { M := M, basepoint := p, metric := g i }

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- With a uniform upper bound on intrinsic radius and lower bound on injectivity,
and eventual bounds at each curvature derivative order, there is a smooth limit
metric on the same manifold and a single subsequence of global diffeomorphisms
fixing the marked point and realizing smooth convergence in all orders. -/
theorem exists_global_convergent_reparametrization (g : ℕ → SmoothRiemannianMetric I M) (p : M)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hrad : ∀ᶠ i in atTop, ∀ x, riemannianEDistOf (g i) p x ≤ ENNReal.ofReal R)
    (hinj : ∀ᶠ i in atTop, ∀ x, HasInjRadiusAt ((fixedPointedMetricSequence g p).obj i) x η)
    (hjets : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x, curvDerivNorm k (g i) x ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ h : SmoothRiemannianMetric I M,
      ∃ Φ : ℕ → (M ≃ₘ⟮I,I⟯ M), (∀ i, Φ i p = p) ∧
        MetricCInfConvergenceOnCompacts (fun i => Diffeomorph.pullbackMetricCross
          (g (σ i)) (Φ i)) h h := by
  let X := fixedPointedMetricSequence g p
  have hc : SeqMetricComplete X := ⟨fun i => (RiemannianMetricComplete.of_compact (g i)).1⟩
  have conn (i : ℕ) : ConnectedSpace (X.obj i).M := inferInstanceAs (ConnectedSpace M)
  obtain ⟨D,hcan,_,hconn⟩ := exists_canonical_metric_compact_limit_of_local_curvature_injectivity
    X hc conn (fun _ _ k => by
      obtain ⟨C,hC,h⟩ := hjets k
      exact ⟨C,hC,h.mono fun _ hi x _ => hi x⟩)
    (fun _ _ => ⟨η,hη,hinj.mono fun _ hi x _ => hi x⟩)
  let := hconn
  let : ∀ i, CompactSpace (X.obj i).M := fun _ => inferInstanceAs (CompactSpace M)
  obtain ⟨n,Φ,hm,hconv⟩ := D.exists_global_metric_convergence hcan hR hrad
  let σ (i : ℕ) := D.subseq (i+n)
  let j : M ≃ₘ⟮I,I⟯ D.limit.M := (Φ 0).symm
  have hmark (i : ℕ) : Φ i D.limit.basepoint = p :=
    (hm i _).trans (D.maps.basepoint_map _)
  have hj : j p = D.limit.basepoint :=
    (Φ 0).injective (((Φ 0).apply_symm_apply p).trans (hmark 0).symm)
  refine ⟨σ,D.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h n),
    Diffeomorph.pullbackMetricCross D.limit.metric j,fun i => j.trans (Φ i),fun i => ?_,?_⟩
  · change Φ i (j p) = p
    rw [hj,hmark]
  · have h := metricCInfConvOnCompacts_pullbackCross _ _ _ j hconv
    simp only [Diffeomorph.pullbackMetricCross_trans] at h
    exact h

end DifferentialGeometry.CheegerGromovCompactness
