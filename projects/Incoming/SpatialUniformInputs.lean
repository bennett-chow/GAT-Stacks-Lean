/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAffineInputs
import OriginalRelativeDetSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLocalOrders

/-! # Uniform chart data along a fixed smoothing step -/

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

/-- A smooth family on one compact parameter range controls every
finite jet. The tail identity is local and the prefix may be arbitrary
smooth functions on the same closed patch. -/
def SpatialUniformJets {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set X) (P : ℝ × X → F) (f : ℕ → X → F) (k : ℕ) : Prop :=
  IsOpen U → IsCompact (closure U) →
  (∀ t : ℝ, ∀ z ∈ closure U, ContDiffAt ℝ ∞ P (t,z)) →
  (∀ j, ∀ z ∈ closure U, ContDiffAt ℝ ∞ (f j) z) →
  (∀ᶠ j in atTop, ∃ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ U, f j z = P (t,z)) →
  ∀ᶠ B : ℝ in atTop, ∀ j, nativeJetBound U B k (f j)

/-- Smoothness of the real chart log volume of the fixed form. -/
def SpatialReferenceJet (x : G) (b : Frame) (h : Form₂) : Prop :=
  IsReal11 h → (∀ y, PosAt h y) →
  ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ (spatialLogVolume x b h) z

/-- The tensor coefficient of a thickened form is a smooth family
through zero, with no positivity required at parameter zero. -/
def SpatialBackgroundJets (x : G) (U : Set E) (A h : Form₂) (δ : ℕ → ℝ) (k : ℕ) : Prop :=
  IsOpen U → IsCompact (closure U) → closure U ⊆ (chartAt E x).target →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) →
  ∀ᶠ B : ℝ in atTop, ∀ j, nativeJetBound U B k (spatialTensor x (A + δ j • h))

/-- The prescribed regular part of the local equation, in a fixed
inverse chart. The previous potentials need only be eventually affine
in the thickening on this patch. -/
def SpatialDensityJets (x : G) (b : Frame) (U : Set E) (h : Form₂)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (l : ℝ) (r : ℕ → Sc) (k : ℕ) : Prop :=
  let c := chartAt E x
  IsOpen U → IsCompact (closure U) → closure U ⊆ c.target →
  IsReal11 h → (∀ y, PosAt h y) →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → (∀ z ∈ closure U, ∀ i, 0 < D i (c.symm z)) →
  (∃ w v : Sc, ∀ᶠ j in atTop, ∀ z ∈ U,
      r j (c.symm z) = w (c.symm z) + δ j * v (c.symm z)) →
  ∀ᶠ B : ℝ in atTop, ∀ j, nativeJetBound U B k (fun z =>
    (-l * r j (c.symm z) + q (c.symm z) +
      ∑ i, a i * Real.log (δ j + D i (c.symm z))) + spatialLogVolume x b h z)

/-- Recover two smooth functions on the compact manifold by fixing
two distinct old slices. No continuation of a singular potential or
its pole across the divisor is needed. -/
def SpatialAffineTail {X : Type*} (y : X → G) (U : Set X) (δ : ℕ → ℝ) (r : ℕ → Sc) : Prop :=
  (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
  (∃ f g : X → ℝ, ∀ᶠ j in atTop, ∀ z ∈ U, r j (y z) = f z + δ j * g z) →
  ∃ w v : Sc, ∀ᶠ j in atTop, ∀ z ∈ U, r j (y z) = w (y z) + δ j * v (y z)


end MMPCheck.Projective
end
