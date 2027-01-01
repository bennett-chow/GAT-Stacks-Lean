/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceInputs
import OriginalKahlerForcingSources
import OriginalExteriorLineSources

/-! # Local chart statements for the actual exponential equation -/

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

/-- The chart tensor includes the complex structure in the second slot. -/
def spatialTensor (x : G) (θ : Form₂) (z : E) : Bilin :=
  chart_twist (DifferentialForm.chartPullback (chartAt E x) θ z)

/-- Real log volume with respect to a fixed real basis. -/
def spatialLogVolume (x : G) (b : Frame) (θ : Form₂) (z : E) : ℝ :=
  Real.log (Real.sqrt (Matrix.of fun i j => spatialTensor x θ z (b i) (b j)).det)

/-- Work directly with the equality for the physical volume ratio.
The reference contribution is taken in the very same basis. -/
def SpatialChartLaw (x : G) (b : Frame) (U : Set E) (h θ Ω : Form₂)
    (u : Sc) (l : ℝ) (f : E → ℝ) : Prop :=
  let c := chartAt E x
  U ⊆ c.target → IsReal11 h → (∀ y, PosAt h y) →
  IsReal11 θ → DifferentialForm.exteriorDerivative θ = 0 →
  IsReal11 Ω → (∀ y, PosAt Ω y) → Ω = θ + manifoldDdc J u u.contMDiff →
  (∀ z ∈ U, volumeRatio Ω h (c.symm z) = Real.exp (f z + l * u (c.symm z))) →
  SpatialLogLaw U (spatialTensor x Ω) (spatialTensor x θ) (spatialLogVolume x b Ω)
    (fun z => u (c.symm z)) (fun z => f z + spatialLogVolume x b h z) l

/-- Local chart order and jets of the prescribed data suffice. The
constant is chosen before the forms and the unknown potential. -/
def SpatialBallFirst (x : G) (b : Frame) (r l R C : ℝ) : Prop :=
  let c := chartAt E x
  let U := Metric.ball (c x) (3 * r)
  let V := Metric.closedBall (c x) (2 * r)
  0 < r → U ⊆ c.target → 0 ≤ l → 1 ≤ R → (∀ i, ‖b i‖ ≤ R) → 0 ≤ C →
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
    IsReal11 h → (∀ y, PosAt h y) → IsReal11 θ → DifferentialForm.exteriorDerivative θ = 0 →
    IsReal11 Ω → (∀ y, PosAt Ω y) → Ω = θ + manifoldDdc J u u.contMDiff →
    (∀ z ∈ U, volumeRatio Ω h (c.symm z) = Real.exp (f z + l * u (c.symm z))) →
    nativeJetBound U C 3 (fun z => f z + spatialLogVolume x b h z) →
    nativeJetBound U C 1 (spatialTensor x θ) →
    let g := spatialTensor x Ω
    (∀ z ∈ U, ∀ a : E, ‖a‖ ^ 2 ≤ R * g z a a ∧ g z a a ≤ R * ‖a‖ ^ 2) →
    ∀ z ∈ V, ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
      |fderiv ℝ (fun p => g p a d) z v| ≤ D


end MMPCheck.Projective
end
