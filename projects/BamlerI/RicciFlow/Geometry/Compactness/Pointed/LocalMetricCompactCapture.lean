/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Compactness.Pointed.NestedMetricExtraction

/-!
# Actual metric agreement and compact inverse capture

Metric agreement is needed only on the original controlled target ball. The
nested extraction keeps its outer domain, so the inner compact core remains
inside the convergence domain. Inverse capture uses the same partial
inverse; it introduces no replacement maps or completeness of the limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- A metric agreeing on the original controlled ball has the same actual
pullback on the retained OUTER convergence domain. Both compact closures,
the inner target-ball capture and the outer image bound are preserved. -/
theorem exists_nested_pointed_metric_convergence_of_local_metric_agreement
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (g₀ : ∀ k, SmoothRiemannianMetric I (X.obj k).M)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → HasInjRadiusAt (I := I) (X.obj k) x η)
    (hmetric : ∀ᶠ k in atTop, ∀ y ∈ riemannianBallOf
      (X.obj k).metric (X.obj k).basepoint R,
      (g₀ k).inner y = (X.obj k).metric.inner y) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ Q : Type uE, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace E Q, letI := charts
      ∃ hman : IsManifold (modelWithCornersSelf ℝ E) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hSecond : SecondCountableTopology Q, letI := hSecond
      ∃ (gQ : SmoothRiemannianMetric (modelWithCornersSelf ℝ E) Q)
        (V U : TopologicalSpace.Opens Q) (q : Q)
        (Phi : ∀ k, PartialDiffeomorph (modelWithCornersSelf ℝ E) I Q
          (X.obj (phi k)).M ∞)
        (G : ℕ → SmoothRiemannianMetric (modelWithCornersSelf ℝ E) U),
        IsCompact (closure (V : Set Q)) ∧ IsCompact (closure (U : Set Q)) ∧
        closure (V : Set Q) ⊆ U ∧ q ∈ V ∧
        (∀ k, closure (U : Set Q) ⊆ (Phi k).source) ∧
        (∀ k, Phi k q = (X.obj (phi k)).basepoint) ∧
        (∀ k, riemannianClosedBallOf (X.obj (phi k)).metric
          (X.obj (phi k)).basepoint r ⊆ (Phi k) '' (V : Set Q)) ∧
        (∀ k, (Phi k) '' closure (U : Set Q) ⊆
          riemannianBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint R) ∧
        (∀ k (x : U) (v w : TangentSpace (modelWithCornersSelf ℝ E) x),
          (G k).inner x v w = (g₀ (phi k)).inner (Phi k x)
            (mfderiv (modelWithCornersSelf ℝ E) I (Phi k) (x : Q) v)
            (mfderiv (modelWithCornersSelf ℝ E) I (Phi k) (x : Q) w)) ∧
        MetricCInfConvergenceOnCompacts G (gQ.restrictOpen U) (gQ.restrictOpen U) := by
  classical
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hSecond, gQ, V, U, q, Phi, G,
    hV, hU, hVU, hq, hsource, hbase, hcapture, hupper, hG, hconv⟩ :=
    exists_nested_pointed_metric_convergence_of_local_curvature_injectivity
      X hcomplete hconn hr hrR hη hjets hinj
  let _ := top
  let _ := charts
  let _ := hman
  let _ := hT2
  let _ := hSecond
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hphi.tendsto_atTop.eventually hmetric)
  let shift : ℕ → ℕ := fun k => k + N
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨phi ∘ shift, hphi.comp hshift, Q, top, charts, hman, hT2, hSecond,
    gQ, V, U, q, (fun k => Phi (shift k)), (fun k => G (shift k)),
    hV, hU, hVU, hq, (fun k => hsource (shift k)), (fun k => hbase (shift k)),
    (fun k => hcapture (shift k)), (fun k => hupper (shift k)), ?_,
    hconv.comp_subseq hshift⟩
  intro k x v w
  have himage : Phi (shift k) x ∈ riemannianBallOf
      (X.obj (phi (shift k))).metric (X.obj (phi (shift k))).basepoint R :=
    hupper (shift k) ⟨x, subset_closure x.property, rfl⟩
  have heq := hN (shift k) (by dsimp only [shift]; omega) (Phi (shift k) x) himage
  exact (hG (shift k) x v w).trans (congrArg
    (fun B => B (mfderiv (modelWithCornersSelf ℝ E) I (Phi (shift k)) (x : Q) v)
      (mfderiv (modelWithCornersSelf ℝ E) I (Phi (shift k)) (x : Q) w)) heq.symm)

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PartialDiffeomorph

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Nested image capture puts the actual inverse points in one compact subset
of the outer domain. No metric completeness or properness of the limit is
needed. This topological corollary applies to the domains produced above. -/
theorem compact_core_of_nested_image_capture
    (Phi : PartialDiffeomorph I J M N ∞)
    (V U : TopologicalSpace.Opens M)
    (hV : IsCompact (closure (V : Set M)))
    (hVU : closure (V : Set M) ⊆ U)
    (hsource : (U : Set M) ⊆ Phi.source)
    {A : Set N} (hcapture : A ⊆ Phi '' (V : Set M)) :
    IsCompact ((Subtype.val : U → M) ⁻¹' closure (V : Set M)) ∧
      ∀ y ∈ A, y ∈ Phi.target ∧ Phi.symm y ∈ closure (V : Set M) ∧
        Phi (Phi.symm y) = y := by
  have hK : IsCompact ((Subtype.val : U → M) ⁻¹' closure (V : Set M)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hV
      (by simpa only [Subtype.range_val] using hVU)
  refine ⟨hK, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hcapture hy
  have hxsource : x ∈ Phi.source := hsource (hVU (subset_closure hx))
  have htarget : Phi x ∈ Phi.target := Phi.map_source hxsource
  refine ⟨htarget, ?_, Phi.right_inv htarget⟩
  have hinverse : Phi.symm (Phi x) = x := Phi.left_inv hxsource
  rw [hinverse]
  exact subset_closure hx

end DifferentialGeometry.PartialDiffeomorph
