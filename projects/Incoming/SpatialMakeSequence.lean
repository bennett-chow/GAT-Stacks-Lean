/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCompactInputs
import SpatialUniformApplication
import SpatialAtlasApproximation

/-! # One sequence with uniform ellipticity and bounds at each order -/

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

open DifferentialGeometry.CheegerGromovCompactness

open private jet_lower from OriginalPotentialJetSourceSources
open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Apply every fixed order to the actual tail of the approximations.
The order zero application controls ellipticity from the start. -/
theorem spatial_make_sequence [Nontrivial E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (θ : Form₂) (l : ℝ) (z : Sc) :
    SpatialMakeSequence x r θ l z := by
  unfold SpatialMakeSequence
  intro c U p hr cov ht pt cl hl
  let b := Module.finBasis ℝ E
  have supply (k : ℕ) := spatial_uniform_application x r b k θ l z hr cov ht pt cl hl
  let τ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have sol (j : ℕ) : ∃ u : Sc, (∀ y, PosAt (spatialMAForm θ u) y) ∧
      spatialCoverJets U p (j + 3) (fun y => spatialLogMap θ l u y - z y) 1 ∧
      ∀ y, |spatialLogMap θ l u y - z y| ≤ τ j := by
    obtain ⟨_,_,approx⟩ := spatial_atlas_approximation x r b j θ l z hr cov ht pt cl hl (supply j)
    obtain ⟨u,e,po,he,err,_,val⟩ := approx (τ j) (by unfold τ; positivity)
    have small : e ≤ 1 := he.2.trans (one_div_le_one_div_of_le one_pos
      (show (1 : ℝ) ≤ (j : ℝ) + 1 by simp) |>.trans (by norm_num))
    exact ⟨u,po,fun i => jet_mono (err i) small,val⟩
  choose u po jet val using sol
  have tail (k j : ℕ) (hj : k ≤ j) : spatialCoverJets U p (k + 3)
      (fun y => spatialLogMap θ l (u j) y - 1 * z y) 1 := by
    simp only [one_mul]
    exact fun i => jet_lower (by omega) (jet j i)
  have ho (j) : IsReal11 (spatialMAForm θ (u j)) :=
    isReal11_add ht (isReal11_manifoldDdc (u j).contMDiff)
  refine ⟨u,po,?_,?_,?_⟩
  · intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
      rw [Real.norm_eq_abs]
      exact val j y) tendsto_one_div_add_atTop_nhds_zero_nat
  · obtain ⟨R,C,hR,_,_,_,data⟩ := supply 0
    refine ⟨R,hR,?_⟩
    intro j i y hy v
    have h := (data 1 ⟨zero_le_one,le_rfl⟩ (u j) (ho j) (po j) 1 ⟨zero_le_one,le_rfl⟩
      (tail 0 j (Nat.zero_le j))).1 i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,order,_⟩ := h
    exact (order y (ball_subset_ball (by linarith [(hr i).1] : r i ≤ 3 * r i) hy) v).1
  · intro k
    obtain ⟨R,C,hR,hb,hC,_,data⟩ := supply k
    choose D _hD bound using fun i => spatial_no_loss (x i) b (r i) l R C k (hr i).1
      (ball_subset_closedBall.trans (hr i).2) hl.le hR hb hC (r i) (by linarith [(hr i).1])
    obtain ⟨L,hL,le⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_all.mpr fun i => eventually_ge_atTop (D i))).exists
    refine ⟨L,hL,?_⟩
    filter_upwards [eventually_ge_atTop k] with j hj
    have h := (data 1 ⟨zero_le_one,le_rfl⟩ (u j) (ho j) (po j) 1 ⟨zero_le_one,le_rfl⟩
      (tail k j hj)).1
    exact fun i => jet_mono (jet_lower (by omega) (bound i θ θ _ (u j) _ (h i))) (le i)


end MMPCheck.Projective
end
