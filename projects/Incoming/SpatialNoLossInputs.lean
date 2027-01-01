/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetInputs
import OriginalJetPrecompositionSources

/-! # The two derivatives needed to retain the tracking order -/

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

/-- The same data of order k + 3 bound the potential at order k + 5.
Any fixed radius inside the first-derivative estimate is available. -/
def SpatialNoLoss (x : G) (b : Frame) (r l R C : ℝ) (k : ℕ) : Prop :=
  let c := chartAt E x
  0 < r → ball (c x) (3 * r) ⊆ c.target → 0 ≤ l → 1 ≤ R → (∀ i, ‖b i‖ ≤ R) → 1 ≤ C →
  ∀ s : ℝ, s < 3 * r / 2 →
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
      SpatialJetData x b r l R C (k + 3) h θ Ω u f →
      nativeJetBound (ball (c x) s) B (k + 3 + 2) (fun z => u (c.symm z))

/-- A common bound on a finite covering family at any one order. -/
def spatialCoverJets {N : ℕ} (U : Fin N → Set E) (p : Fin N → E → G) (k : ℕ)
    (f : G → ℝ) (e : ℝ) : Prop :=
  ∀ i, nativeJetBound (U i) e k (f ∘ p i)

/-- Overlap estimates retain the entire order on the enlarged balls. -/
def SpatialCoverEnlarge (k : ℕ) : Prop :=
  ∀ {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => ball (c i (x i)) (r i)
    let V := fun i => ball (c i (x i)) (3 * r i)
    let p := fun i => ((c i).symm : E → G)
    (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : G, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∀ S : ℝ, 0 ≤ S → ∃ L : ℝ, 0 ≤ L ∧ ∀ f : G → ℝ,
      spatialCoverJets U p k f S → spatialCoverJets V p k f L

/-- The tracking class is additive and controls errors everywhere,
also at clocks where the path is only known by finite steps. -/
def SpatialCoverErrors {N : ℕ} (U : Fin N → Set E) (p : Fin N → E → G) (k : ℕ) : Prop :=
  (∀ i, IsOpen (U i)) → (∀ x, ∃ i y, y ∈ U i ∧ p i y = x) →
    let R := spatialCoverJets U p k
    R 0 0 ∧ (∀ f a g b, R f a → R g b → R (f + g) (a + b)) ∧
      (∀ f e, R f e → ∀ x, |f x| ≤ e)


end MMPCheck.Projective
end
