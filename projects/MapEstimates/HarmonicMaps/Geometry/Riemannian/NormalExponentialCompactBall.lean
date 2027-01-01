/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.PathLifting
import DifferentialGeometry.Geometry.Exponential.Smoothness.Framed
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Bundle.FiberBundleHausdorff


/-! # Compact original metric balls from a normal exponential window

Source: Chapter4, `l:stationary:normal_window_compact` in the complete
working V152 manuscript. This local result does not close Theorem 5.5.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An actual exponential-domain and local-diffeomorphism window makes every
strictly smaller original closed metric ball compact. The source need not be
complete or connected, and global exponential injectivity is not needed. -/
theorem isCompact_riemannianClosedBallOf_of_framedExpMap
    (g : SmoothRiemannianMetric I M) (p : M) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    IsCompact (riemannianClosedBallOf g p r) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := hr.trans_lt hrs
  have hsRsub : Metric.ball (0 : E) s ⊆ Metric.ball (0 : E) R :=
    Metric.ball_subset_ball hsR.le
  have hclosed : Metric.closedBall (0 : E) s ⊆ Metric.ball (0 : E) R :=
    Metric.closedBall_subset_ball hsR
  have hK : IsCompact (framedExpMap g p '' Metric.closedBall (0 : E) s) := by
    apply (isCompact_closedBall (0 : E) s).image_of_continuousOn
    intro z hz
    exact (contMDiffAt_framedExpMap g p (hdom z (hclosed hz))).continuousAt.continuousWithinAt
  apply hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p r)
  intro q hq
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hEnorm : IsMetricNorm g := tensor0SBundle_enorm_eq_riemannianBundle_enorm g
  have hqs : riemannianEDist I p q < ENNReal.ofReal s := by
    change riemannianEDistOf g p q < ENNReal.ofReal s
    exact hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hrs)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hqs
  have hlocs : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) s) :=
    fun z => hloc ⟨z, hsRsub z.2⟩
  obtain ⟨η, hη⟩ := exists_isLiftOn_framedExpMap g hEnorm p zero_le_one hγ hγ0 hlen
    (fun z hz => hdom z (hsRsub hz)) hlocs
  refine ⟨η 1, Metric.ball_subset_closedBall (hη.mapsTo ⟨zero_le_one, le_rfl⟩), ?_⟩
  exact ((hη.2.2 1 ⟨zero_le_one, le_rfl⟩).2).trans hγ1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
