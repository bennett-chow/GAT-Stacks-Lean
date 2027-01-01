/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialVelocityInputs
import OriginalLineTraceSources

/-! # The physical shift in the signed chart equation -/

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

local notation "d" => Module.finrank ℝ E
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The physical real Laplacian is minus the frozen trace.
At a given point every real orthonormal frame gives this identity. -/
theorem spatial_velocity_chart [T2Space G] (x : G) (Ω : Form₂) : SpatialVelocityChart x Ω := by
  unfold SpatialVelocityChart
  intro c g ho po cl q
  have pos : nativePositiveChart c.target g := by
    obtain ⟨g', he, hp, _⟩ := native_chart_connection Ω ho po cl x
    have same : g' = g := by
      ext z v w
      exact he z v w
    exact same ▸ hp
  refine ⟨pos,(native_chart_trace Ω ho po cl x g (fun _ _ _ => rfl)).1,?_⟩
  intro l w z eq y hy b hb
  have h := native_chart_laplacian Ω ho po cl w x y hy b hb
  refine h.trans ((congrArg Neg.neg (eq (c.symm y))).trans ?_)
  ring


end MMPCheck.Projective
end
