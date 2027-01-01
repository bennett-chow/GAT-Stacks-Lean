/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCompactInputs

/-! # From directional jets to iterated operator norms -/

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

open private operator_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeMetricJetLift
open private jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

universe u v

private theorem next_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {k : ℕ} {C : ℝ}
    (op : IsOpen U) (hc : 0 ≤ C) {f : X → Y} (jet : nativeJetBound U C (k + 1) f) :
    nativeJetBound U C k (fderiv ℝ f) :=
  operator_jets op hc _ (fun y hy => ((jet_zero jet).1 y hy).fderiv_right (by simp)) jet.2

private theorem higher_bound {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {C : ℝ} (op : IsOpen U) (hc : 0 ≤ C) (k : ℕ)
    {Y : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y)
    (jet : nativeJetBound U C k f) (y : X) (hy : y ∈ U) : ‖iteratedFDeriv ℝ k f y‖ ≤ C := by
  induction k generalizing Y with
  | zero => rw [norm_iteratedFDeriv_zero]; exact jet.2.1 y hy
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact ih _ (next_derivative op hc jet)

/-- The operator-norm passage has no factor depending on
the order of the jet or the dimension of the range. -/
theorem spatial_iterated_bound : SpatialIteratedBound := by
  intro X _ _ F _ _ U k C op hc f jet y hy
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact jet.2.1 y hy
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact higher_bound op hc k _ (next_derivative op hc jet) y hy


end MMPCheck.Projective
end
