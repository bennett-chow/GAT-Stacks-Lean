/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetInputs
import OriginalJetAbsorptionSources

/-! # Absorption and interior orders for a fixed shifted Laplacian -/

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

/-- Absorb the contribution of the solution to the right hand
side, using a single interpolation parameter over the whole atlas.
In the application the signed trace uses a = -2l and f = -2z. -/
def SpatialShiftSecond (a : ℝ) : Prop :=
  ∀ {N : ℕ} (x : Fin N → G) (r s : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => ball (c i (x i)) (r i)
    let V := fun i => ball (c i (x i)) (2 * r i)
    let O := fun i => ball (c i (x i)) (s i)
    let p := fun i => ((c i).symm : E → G)
    (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : G, ∃ i z, z ∈ U i ∧ p i z = y) →
    (∀ i, r i ≤ s i ∧ s i < 2 * r i) →
    ∀ R C : ℝ, 1 ≤ R → 1 ≤ C → ∃ L : ℝ, 1 ≤ L ∧ ∀ u : G → ℝ,
      (∀ y, ‖u y‖ ≤ C) →
      (∀ i, (∀ z ∈ V i, ContDiffAt ℝ ∞ (u ∘ p i) z) ∧
        ∃ (g : E → Bilin) (f : E → ℝ),
          nativePositiveChart (c i).target g ∧ nativeFrameCover (c i).target g ∧
          SpatialMetricFirst (V i) g R ∧ nativeJetBound (V i) C 0 f ∧
          ∀ z ∈ V i, ∀ d : Frame, Matrix.of (fun j k => g z (d j) (d k)) = 1 →
            nativeMetricTrace d z (u ∘ p i) = a * u (p i z) + f z) →
      ∀ i, nativeJetBound (O i) L 2 (u ∘ p i)

/-- On nested balls the preceding order controls the lower term.
The source and inverse trace need precisely the requested order. -/
def SpatialShiftHigher (p : E) (r s a : ℝ) (k : ℕ) : Prop :=
  let V := ball p s
  let O := ball p r
  0 < r → r < s → ∀ R C : ℝ, 1 ≤ R → 1 ≤ C → ∃ L : ℝ, 1 ≤ L ∧
    ∀ (U : Set E) (g : E → Bilin), nativePositiveChart U g → nativeFrameCover U g →
      V ⊆ U → SpatialMetricFirst V g R →
      ∀ (Q : E → Bilin →L[ℝ] ℝ) (u f : E → ℝ),
        (∀ z ∈ V, ∀ d : Frame,
          Matrix.of (fun i j => g z (d i) (d j)) = 1 → Q z = nativeFrozenTraceMap d) →
        nativeJetBound V C k Q → nativeJetBound V C 2 u → nativeJetBound V C k f →
        (∀ z ∈ V, Q z (fderiv ℝ (fderiv ℝ u) z) = a * u z + f z) →
        nativeJetBound O L (k + 2) u


end MMPCheck.Projective
end
