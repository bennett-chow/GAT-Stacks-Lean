/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetInputs
import RicciFlow.Analysis.Elliptic.InteriorBootstrap

/-! # From local jet bounds to the centered interior estimates -/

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

local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

/-- Index zero in BoundsThrough already counts a first derivative.
Transport by an affine map between possibly different model spaces. -/
def SpatialAffineBounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (V : Set W)
    (p : X) (L : W →L[ℝ] X) (k : ℕ) (u : ℕ → X → F) (w : ℕ → W → F) : Prop :=
  IsOpen U → IsOpen V → MapsTo (fun z => p + L z) V U →
  (∀ j, ∀ z ∈ V, w j z = u j (p + L z)) →
  (∃ B : ℝ, 0 ≤ B ∧ ∀ j, nativeJetBound U B (k + 1) (u j)) →
  Real.BoundsThrough V k w

local notation "κ" => Fin (Module.finrank ℂ E)

/-- Keep the original preferred coordinates on the regular open.
Only equality of the charts near the chosen point is used. -/
def SpatialCenteredGain (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (T : (κ → ℂ) → Ω) (u : ℕ → Sc) (r : ℝ) : Prop :=
  let c := chartAt E x.val
  0 < r →
  (∀ z, T z = (extChartAt I x).symm (extChartAt I x x + e.equivFun.symm z)) →
  (∀ k, ∃ D : ℝ, 0 ≤ D ∧ ∀ j,
    nativeJetBound (ball (c x.val) r) D k (fun z => u j (c.symm z))) →
  ∃ U : Set (κ → ℂ), IsOpen U ∧ 0 ∈ U ∧ Real.HasInteriorGain U (fun j z => u j (T z).val)

/-- The jet bounds for a fixed step can depend on the requested
order. Use one neighborhood for all orders and all approximants. -/
def SpatialFamilyGain (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (T : (κ → ℂ) → Ω) (r l : ℝ) (u : ℕ → Sc) : Prop :=
  let c := chartAt E x.val
  0 < r → ball (c x.val) (3 * r) ⊆ c.target → 0 ≤ l →
  (∀ z, T z = (extChartAt I x).symm (extChartAt I x x + e.equivFun.symm z)) →
  (∀ k : ℕ, ∃ (b : Frame) (R C : ℝ), 1 ≤ R ∧ (∀ i, ‖b i‖ ≤ R) ∧ 1 ≤ C ∧
    ∀ j, ∃ (h θ Ξ : DifferentialForm I G 2) (f : E → ℝ),
      SpatialJetData x.val b r l R C (k + 3) h θ Ξ (u j) f) →
  ∃ U : Set (κ → ℂ), IsOpen U ∧ 0 ∈ U ∧ Real.HasInteriorGain U (fun j z => u j (T z).val)


end MMPCheck.Projective
end
