/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftElliptic
import OriginalDensityEllipticitySources

/-! # Uniform chart comparison from the shifted log map -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open private density_unit density_log_smooth from OriginalDensityEllipticitySources
open private jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Small balls control the intrinsic Hessian globally. Use the
resulting metric comparison on the closed triple balls. -/
theorem spatial_atlas_order [Nontrivial E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (θ : Form₂) (l C : ℝ) :
    SpatialAtlasOrder x r θ l C := by
  unfold SpatialAtlasOrder
  intro c U p hr cov ht pt cl hl hC
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hk (i) : IsCompact (closure (U i)) :=
    (isCompact_closedBall _ (r i)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hs (i) : closure (U i) ⊆ (c i).target :=
    closure_ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (show r i ≤ 3 * r i by linarith [(hr i).1])).trans (hr i).2)
  obtain ⟨B,hb,order⟩ := native_chart_order θ pt x U hk hs cov
  obtain ⟨A,ha,ell⟩ := spatial_shift_elliptic θ l (B * C) C ht pt cl hl (mul_nonneg hb hC)
  filter_upwards [eventually_all.mpr fun i => native_chart_metric_orders (x i)
    (closedBall (c i (x i)) (3 * r i)) θ A (isCompact_closedBall _ _) (hr i).2 pt ha]
    with R hR
  intro u po jet i y hy v
  let Ω := spatialMAForm θ u
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  let f : Sc := ⟨spatialLogMap θ l u,
    (density_log_smooth Ω θ ho po ht pt).sub (contMDiff_const.mul u.contMDiff)⟩
  have cap (a : G) : |f a| ≤ C := by
    obtain ⟨j,z,hz,rfl⟩ := cov a
    rw [← Real.norm_eq_abs]
    exact (jet_zero (jet j)).2.1 z hz
  have bound := ell u po f (fun _ => rfl) cap (by
    apply order _ _ hC
    intro j z hz w hw
    exact density_unit (x j) (U j) f _ (jet j) z hz (hs j (subset_closure hz)) w hw)
  exact hR i Ω bound y (ball_subset_closedBall hy) v


end MMPCheck.Projective
end
