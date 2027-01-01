/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialNoLossInputs
import OriginalGradientInterpolationSources

/-! # Control of the same global error throughout a finite atlas -/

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

open private transfer_order from OriginalGradientInterpolationSources
open private jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_null jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

/-- The fixed transition functions enlarge the cover at the
same order before any correction is chosen. -/
theorem spatial_cover_enlarge (k : ℕ) : SpatialCoverEnlarge (E := E) (G := G) k := by
  unfold SpatialCoverEnlarge
  intro N x r c U V p hr hcov S hs
  obtain ⟨L,hL,h⟩ := transfer_order k x r hr hcov S hs
  exact ⟨L, zero_le_one.trans hL, h⟩

omit [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℂ, E) ∞ G] in
/-- Add the errors chart by chart. Each point has an original
cover witness, so the zero-order part bounds the global value. -/
theorem spatial_cover_errors {N : ℕ} (U : Fin N → Set E) (p : Fin N → E → G) (k : ℕ) :
    SpatialCoverErrors U p k := by
  intro ho cov R
  refine ⟨fun i => jet_null (ho i) k, fun _ _ _ _ hf hg i =>
    jet_plus (ho i) (hf i) (hg i), ?_⟩
  intro f e he x
  obtain ⟨i,y,hy,rfl⟩ := cov x
  rw [← Real.norm_eq_abs]
  exact (jet_zero (he i)).2.1 y hy


end MMPCheck.Projective
end
