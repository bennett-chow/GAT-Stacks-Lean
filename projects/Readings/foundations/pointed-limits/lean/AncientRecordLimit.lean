/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureAncientKappaLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureMetricLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureLocalFlowLimits
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureMixedConvergence

/-! # A single ancient limit for scalar curvature records of a closed flow -/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter Set
open scoped _root_.Topology _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Positive scalar records tending to infinity yield a single marked ancient
kappa-solution, with the very same comparison maps on every finite backward
window. The noncollapsing constant depends on the original flow. -/
theorem exists_ancient_kappa_limit_of_scalar_records {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (x : ℕ → M) (t : ℕ → ℝ)
      (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i s, s ∈ Icc 0 (t i) → ∀ y : M, S.scalar s y ≤ S.scalar (t i) (x i)) →
      Tendsto t atTop (𝓝 T) →
      Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop →
      let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
      ∃ (P : MetricCompactLimit (X.atTime 0)) (ρ : ℕ → ℕ), StrictMono ρ ∧
        ∃ (G : ℝ → SmoothRiemannianMetric I3 P.limit.M)
          (hsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
            (RealTimeInterval.infiniteClosed 0 0 le_rfl))),
          let L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval := {
            M := P.limit.M, basepoint := P.limit.basepoint, S := { base.metric := G },
            isSolution := hsol }
          G 0 = P.limit.metric ∧ IsAncientKappaSolution κ L ∧
            PointedFlowScalarAtBase L 1 ∧ PointedFlowScalarBounded L 1 ∧
            ∀ K : Set P.limit.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
              ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
                K ⊆ (P.maps.partialDiffeomorph (ρ i)).source ∧
                Nonempty (MetricComparisonOn G ((X.term (P.subseq (ρ i))).S.base.metric)
                  (P.maps.partialDiffeomorph (ρ i)) K (Icc (-A) 0) order ε) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨κ, hκ, hbelow⟩ := spatial_no_local_collapsing (I := I3) hT S hS hdim (rho := 1) one_pos
  refine ⟨κ, hκ, ?_⟩
  intro x t htmem htpos hpos hmax ht hscalar
  have hθ : 0 < T / 2 := by linarith
  have htlate : ∀ᶠ i in atTop, T / 2 ≤ t i :=
    (ht.eventually_const_lt (by linarith : T / 2 < T)).mono fun _ h => h.le
  obtain ⟨_, _, hmetric⟩ := exists_highCurvatureFlowSequence_noncollapsed_metric_limit hT S hS
  obtain ⟨P, hcan, hconn, hpre, _, _, _, _, _, _⟩ :=
    hmetric (T / 2) hθ x t htmem htpos hpos hmax htlate hscalar
  obtain ⟨N, F, hF, hsrc, hpair, ρ, hρ, G, hG0, hsol, hconv⟩ :=
    exists_highCurvatureFlowSequence_ancient_metric_limit_of_closed_oriented
      hT S hS o x t htmem htpos hpos hscalar P hcan hconn hpre
  obtain ⟨hanc, hbase, hbound⟩ := highCurvatureFlowSequence_ancient_kappa_limit
    hT S hS x t htmem htpos hpos hmax hθ htlate hscalar P hcan hconn hκ hbelow
    N (fun n i => (F n i).base.metric) hsrc hpair ρ hρ G hG0 hsol hconv
  refine ⟨P, ρ, hρ, G, hsol, hG0, hanc, hbase, hbound, ?_⟩
  exact highCurvatureFlowSequence_ancient_limit_mixed_convergence
    hT S hS x t htmem htpos hpos P N F hF hsrc hpair ρ hρ G hsol hconv
-- End of exists_ancient_kappa_limit_of_scalar_records

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
