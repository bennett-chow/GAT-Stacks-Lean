/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetInputs

/-! # Second derivatives from the local metric trace -/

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

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Use the uniform first jet as the lower-order norm in the
interior estimate on the same metric. -/
theorem spatial_second_jet [Nontrivial E] (V O : Set E) (R C : ℝ) :
    SpatialSecondJet V O R C := by
  intro op cv co sub hr hc
  obtain ⟨D, _, source⟩ := native_potential_trace E R C hr hc
  obtain ⟨B, hb, gain⟩ := native_interior_schauder E V O op cv co sub R hr
  have hmax : 1 ≤ max C D := hc.trans (le_max_left _ _)
  refine ⟨B * max C D, one_le_mul_of_one_le_of_one_le hb hmax, ?_⟩
  intro U g A u pos frame inside order hA hu line
  obtain ⟨f, hf, law⟩ := source U V g pos frame inside cv order A u ⟨hA.2.1, hA.2.2⟩ line
  refine gain U g pos frame inside order u f _ (zero_lt_one.trans_le hmax)
    (jet_mono hu (le_max_left _ _)) ?_ ?_
  · exact ⟨fun z hz => (hf.1 z hz).trans (le_max_right _ _),
      fun z hz y hy => (hf.2 z hz y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
  intro z hz d hd
  simpa only [sub_zero] using law z hz d hd 0


end MMPCheck.Projective
end
