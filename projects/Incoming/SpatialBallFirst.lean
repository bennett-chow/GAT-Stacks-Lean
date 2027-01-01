/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialChartLaw
import SpatialForcedDerivative
import SpatialForceEstimate

/-! # Interior metric derivatives from the exponential density -/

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

/-- Apply the corrected force estimate to the actual metric, then
restrict to the ball on which the compact cutoff equals one. -/
theorem spatial_ball_first (x : G) (b : Frame) (r l R C : ℝ) :
    SpatialBallFirst x b r l R C := by
  unfold SpatialBallFirst
  intro c U V hr sub hl hR hb hC
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let K := Metric.closedBall (c x) (5 * r / 2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs : K ⊆ U := Metric.closedBall_subset_ball (by linarith)
  let ρ : ContDiffBump (c x) := ⟨2 * r, 5 * r / 2, by positivity, by linarith⟩
  have hi (z : E) (_ : z ∈ K) (hn : ρ z ≠ 0) : K ∈ 𝓝 z :=
    Metric.closedBall_mem_nhds_of_mem (lt_of_not_ge fun h => hn (ρ.zero_of_le_dist h))
  obtain ⟨B, hB, est⟩ := spatial_force_estimate U K l R C Metric.isOpen_ball hs hl hR hC
  obtain ⟨D, hD, der⟩ := spatial_forced_derivative x b K ρ (2 * l) R B hk (hs.trans sub)
    (fun _ _ => ρ.contDiffAt) hi (mul_nonneg zero_le_two hl) hR hB hb
  refine ⟨D, hD, ?_⟩
  intro h θ Ω u f hh ph ht cl ho po eq ratio hf hA g order z hz a d v ha hd hv
  have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
    rw [eq]
    unfold manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, cl, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  have law := spatial_chart_law x b U h θ Ω u l f sub hh ph ht cl ho po eq ratio
  have force := est _ _ _ _ _ law hf hA
  have hz' : z ∈ K := Metric.closedBall_subset_closedBall (by linarith : 2*r ≤ 5*r/2) hz
  have hbound := der Ω ho po closed force (fun p hp => order p (hs hp)) z hz' a d v ha hd hv
  rw [ρ.one_of_mem_closedBall hz, one_mul] at hbound
  exact hbound


end MMPCheck.Projective
end
