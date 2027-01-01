/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialChartInputs
import SpatialReflectionInputs
import OriginalPotentialJetSourceSources

/-! # Finite orders for an exponential equation on one chart -/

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

/-- Quantitative first order data for a metric on one chart. -/
def SpatialMetricFirst (V : Set E) (g : E → Bilin) (R : ℝ) : Prop :=
  ∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * g z a a ∧ g z a a ≤ R * ‖a‖ ^ 2) ∧
    ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
      |fderiv ℝ (fun q => g q a d) z v| ≤ R

/-- Start the regularity argument from the size of the potential
and bounds on its Levi form. -/
def SpatialInitialJet (p : E) (r R C : ℝ) : Prop :=
  let V := ball p (2 * r)
  0 < r → 1 ≤ R → 1 ≤ C →
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (g A : E → Bilin) (u : E → ℝ),
    SpatialMetricFirst V g R → nativeJetBound V C 1 A →
    (∀ z ∈ V, ContDiffAt ℝ ∞ u z ∧ |u z| ≤ C ∧
      ∀ v, g z v v = A z v v + spatialPlaneTrace u z v / 2) →
    nativeJetBound (ball p (3 * r / 2)) B 1 u

/-- The first interior Schauder application uses the undifferentiated
trace. The right hand side only needs the background values and order. -/
def SpatialSecondJet (V O : Set E) (R C : ℝ) : Prop :=
  IsOpen V → Convex ℝ V → IsCompact (closure O) → closure O ⊆ V → 1 ≤ R → 1 ≤ C →
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : Set E) (g A : E → Bilin) (u : E → ℝ),
    nativePositiveChart U g → nativeFrameCover U g → V ⊆ U →
    SpatialMetricFirst V g R → nativeJetBound V C 0 A → nativeJetBound V C 1 u →
    (∀ z ∈ V, ∀ v, g z v v = A z v v + spatialPlaneTrace u z v / 2) →
    nativeJetBound O B 2 u

/-- Differentiate the potential equation once before applying the
higher linear estimates. The log volume needs only k+1 derivatives
when the potential is already bounded through k+2. -/
def SpatialRaiseJet (x : G) (b : Frame) (V O : Set E) (k : ℕ) (R C : ℝ) : Prop :=
  let c := chartAt E x
  IsOpen V → Convex ℝ V → V ⊆ c.target → IsCompact (closure O) → closure O ⊆ V →
  1 ≤ R → 1 ≤ C → ∃ B : ℝ, 1 ≤ B ∧ ∀ (θ Ω : Form₂) (u : Sc),
    IsReal11 θ → DifferentialForm.exteriorDerivative θ = 0 →
    IsReal11 Ω → (∀ y, PosAt Ω y) → Ω = θ + manifoldDdc J u u.contMDiff →
    SpatialMetricFirst V (spatialTensor x Ω) R →
    nativeJetBound V C (k + 1) (spatialTensor x θ) →
    nativeJetBound V C (k + 1) (spatialLogVolume x b Ω) →
    nativeJetBound V C (k + 2) (fun z => u (c.symm z)) →
    nativeJetBound O B (k + 3) (fun z => u (c.symm z))

/-- Prescribed and zeroth order data. The order m in the jet inputs
refers only to the given background and corrected log density. -/
def SpatialJetData (x : G) (b : Frame) (r l R C : ℝ) (m : ℕ)
    (h θ Ω : Form₂) (u : Sc) (f : E → ℝ) : Prop :=
  let c := chartAt E x
  let U := ball (c x) (3 * r)
  let g := spatialTensor x Ω
  IsReal11 h ∧ (∀ y, PosAt h y) ∧ IsReal11 θ ∧ DifferentialForm.exteriorDerivative θ = 0 ∧
    IsReal11 Ω ∧ (∀ y, PosAt Ω y) ∧ Ω = θ + manifoldDdc J u u.contMDiff ∧
    (∀ z ∈ U, volumeRatio Ω h (c.symm z) = Real.exp (f z + l * u (c.symm z))) ∧
    nativeJetBound U C m (fun z => f z + spatialLogVolume x b h z) ∧
    nativeJetBound U C m (spatialTensor x θ) ∧
    (∀ z ∈ U, ∀ a : E, ‖a‖ ^ 2 ≤ R * g z a a ∧ g z a a ≤ R * ‖a‖ ^ 2) ∧
    ∀ z ∈ U, |u (c.symm z)| ≤ C

/-- All finite orders on one fixed inner ball, with constants chosen
before the solution. Intermediate radii may depend on the order. -/
def SpatialInteriorJets (x : G) (b : Frame) (r l R C : ℝ) (k : ℕ) : Prop :=
  let c := chartAt E x
  0 < r → ball (c x) (3 * r) ⊆ c.target → 0 ≤ l → 1 ≤ R → (∀ i, ‖b i‖ ≤ R) → 1 ≤ C →
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
    SpatialJetData x b r l R C (k + 3) h θ Ω u f →
    nativeJetBound (ball (c x) r) B k (fun z => u (c.symm z))


end MMPCheck.Projective
end
