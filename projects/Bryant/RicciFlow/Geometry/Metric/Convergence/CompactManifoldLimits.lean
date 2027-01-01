/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalCurvatureInjectivity
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseCapture
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Globalization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Global comparison diffeomorphisms for pointed limits of compact manifolds

A uniform upper bound on the intrinsic distances from the marked points puts
the entire source manifold inside one of Qin's inverse-capture balls. The inverse
image is compact and open in the connected limit, hence is the whole limit.
-/
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open PDE.RicciFlow.Perelman.KappaSolutions
universe u a b
variable {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type b} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable {X : PointedRiemannianSeq.{u, a, b} (I := I)}

/-- Once the entire compact source fits in one bounded intrinsic ball, the
canonical pointed comparison map is eventually a diffeomorphism globally. -/
theorem MetricCompactLimit.eventually_global_of_bounded_radius (D : MetricCompactLimit X)
    (hcanonical : ∀ k, D.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData D.maps k) [ConnectedSpace D.limit.M]
    [∀ i, CompactSpace (X.obj i).M] {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ᶠ i in atTop, ∀ x, riemannianEDistOf (X.obj i).metric (X.obj i).basepoint x ≤
      ENNReal.ofReal R) : ∀ᶠ k in atTop, (D.maps.partialDiffeomorph k).source = univ ∧
        (D.maps.partialDiffeomorph k).target = univ := by
  let z := D.limit.basepoint
  let K := riemannianClosedBallOf D.limit.metric z (2*R+1)
  have hc : RiemannianMetricComplete D.limit.metric := ⟨D.limit_complete⟩
  have hK : IsCompact K := hc.closedEBall_isCompact z _
  have hconv : metricSourceConvergesOn D.maps
      (CanonicalMetricCompactness.canonicalSourceData D.maps) K 0 := by
    intro ε hε
    obtain ⟨k,hk⟩ := D.convergence.metrics.converges K hK 0 ε hε
    exact ⟨k,fun j hj => hcanonical j ▸ hk j hj⟩
  have hcap := pointed_metric_eventually_inverse_ball_capture z (r := R) (factor := 2) hR
    (by norm_num) (by linarith : 2*R < 2*R+1) hK hconv
  filter_upwards [hcap,D.strictMono.tendsto_atTop.eventually hd] with k hk hball
  let Φ := D.maps.partialDiffeomorph k
  have ht : Φ.target = univ := eq_univ_of_forall fun y =>
    (hk.2 y (by
      change riemannianEDistOf _ (D.maps.map k D.limit.basepoint) y ≤ _
      rw [show D.maps.map k D.limit.basepoint = (X.obj (D.subseq k)).basepoint from
        D.maps.basepoint_map k]
      exact hball y)).1
  have hsrc : Φ.symm.source = univ := ht
  refine ⟨partialDiffeomorph_target_eq_univ_of_compact_source Φ.symm
    (hsrc ▸ isCompact_univ) (hsrc ▸ ⟨(X.obj (D.subseq k)).basepoint,mem_univ _⟩),ht⟩

/-- The pointed limit itself is compact and simply connected when the approximants
are compact and simply connected, with a uniform upper bound on their radii. -/
theorem MetricCompactLimit.compact_simplyConnected_of_bounded_radius (D : MetricCompactLimit X)
    (hcanonical : ∀ k, D.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData D.maps k) [ConnectedSpace D.limit.M]
    [∀ i, CompactSpace (X.obj i).M] [∀ i, SimplyConnectedSpace (X.obj i).M] {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ᶠ i in atTop, ∀ x, riemannianEDistOf (X.obj i).metric (X.obj i).basepoint x ≤
      ENNReal.ofReal R) : CompactSpace D.limit.M ∧ SimplyConnectedSpace D.limit.M := by
  obtain ⟨k,hs,ht⟩ := (D.eventually_global_of_bounded_radius hcanonical hR hd).exists
  let e := globalDiffeomorphOfUniv (D.maps.partialDiffeomorph k) hs ht
  exact ⟨e.symm.surjective.compactSpace e.symm.continuous,
    e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace⟩

end DifferentialGeometry.CheegerGromovCompactness
