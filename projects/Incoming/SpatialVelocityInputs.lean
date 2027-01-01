/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialNoLossInputs
import SpatialShiftJetInputs
import SpatialTrackingInputs
import OriginalGramJetsSources

/-! # Correction bounds in the real chart Gram matrices -/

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

/-- Use one fixed real basis on the entire coordinate ball. -/
def spatialGram (x : G) (b : Frame) (Ω : Form₂) (z : E) : Mat :=
  Matrix.of fun i j => spatialTensor x Ω z (b i) (b j)

/-- The correction contributes two derivatives in its Gram matrix. -/
def SpatialVariation (x : G) (V : Set E) (k : ℕ) : Prop :=
  let c := chartAt E x
  IsOpen V → V ⊆ c.target → ∀ (C : ℝ), 0 ≤ C → ∀ w : Sc,
    nativeJetBound V C (k + 2) (w ∘ c.symm) →
    nativeJetBound V C k (spatialTensor x (manifoldDdc J w w.contMDiff))

/-- The prescribed log law gives a uniform determinant floor
directly in the chosen basis. -/
def SpatialGramFloor (x : G) (b : Frame) (r l R C : ℝ) (m : ℕ) : Prop :=
  let c := chartAt E x
  let U := ball (c x) (3 * r)
  U ⊆ c.target → ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
    SpatialJetData x b r l R C m h θ Ω u f →
    ∀ z ∈ U, Real.exp (2 * (-(C + ‖l‖ * C))) ≤ (spatialGram x b Ω z).det ∧
      (spatialGram x b Ω z).PosDef

/-- Interpret the physical equation in each orthonormal frame,
retaining the minus sign of the frozen trace. -/
def SpatialVelocityChart (x : G) (Ω : Form₂) : Prop :=
  let c := chartAt E x
  let g := spatialTensor x Ω
  ∀ (ho : IsReal11 Ω) (po : ∀ y, PosAt Ω y), DifferentialForm.exteriorDerivative Ω = 0 →
    let q := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
    nativePositiveChart c.target g ∧ nativeFrameCover c.target g ∧
    ∀ (l : ℝ) (w z : Sc), (∀ y, ΔG q w y = 2 * (l * w y + z y)) →
      ∀ y ∈ c.target, ∀ b : Frame, Matrix.of (fun i j => g y (b i) (b j)) = 1 →
        nativeMetricTrace b y (w ∘ c.symm) = (-2 * l) * w (c.symm y) + (-2) * z (c.symm y)

/-- Transfer from second jets on one larger ball to all the matrix
bounds used in the logarithmic step on the covering ball. -/
def SpatialShiftLocal (x : G) (b : Frame) (r l R C : ℝ) (k : ℕ) : Prop :=
  let c := chartAt E x
  let U := ball (c x) r
  let V := ball (c x) (5 * r / 4)
  0 < r → ball (c x) (3 * r) ⊆ c.target → 0 ≤ l → 1 ≤ R → (∀ i, ‖b i‖ ≤ R) → 1 ≤ C →
  ∃ L : ℝ, 1 ≤ L ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : E → ℝ),
    SpatialJetData x b r l R C (k + 3) h θ Ω u f →
    ∀ (ho : IsReal11 Ω) (po : ∀ y, PosAt Ω y),
      let q := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
      ∀ (w z : Sc), (∀ y, ΔG q w y = 2 * (l * w y + z y)) →
        nativeJetBound V C (k + 3) (fun y => (-2) * z (c.symm y)) →
        nativeJetBound V C 2 (w ∘ c.symm) →
        nativeJetBound U L (k + 3) (spatialGram x b Ω) ∧
        nativeJetBound U L (k + 3) (spatialGram x b (manifoldDdc J w w.contMDiff)) ∧
        nativeJetBound U L (k + 3 + 2) (w ∘ c.symm)

/-- The input bounds concern the given log law and the scalar sizes.
The matrix and derivative bounds are conclusions for the same velocity. -/
def SpatialShiftAtlas (b : Frame) (l R C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => ball (c i (x i)) (r i)
    let V := fun i => ball (c i (x i)) (2 * r i)
    let p := fun i => ((c i).symm : E → G)
    (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : G, ∃ i z, z ∈ U i ∧ p i z = y) →
    0 ≤ l → 1 ≤ R → (∀ i, ‖b i‖ ≤ R) → 1 ≤ C →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (h θ Ω : Form₂) (u : Sc) (f : G → ℝ),
      (∀ i, SpatialJetData (x i) b (r i) l R C (k + 3) h θ Ω u (f ∘ p i)) →
      ∀ (ho : IsReal11 Ω) (po : ∀ y, PosAt Ω y),
        let q := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
        ∀ (w z : Sc), (∀ y, ΔG q w y = 2 * (l * w y + z y)) →
          (∀ y, ‖w y‖ ≤ C) →
          (∀ i, nativeJetBound (V i) C (k + 3) (fun y => (-2) * z (p i y))) →
          ∀ i, nativeJetBound (U i) L (k + 3) (spatialGram (x i) b Ω) ∧
            nativeJetBound (U i) L (k + 3) (spatialGram (x i) b (manifoldDdc J w w.contMDiff)) ∧
            nativeJetBound (U i) L (k + 3 + 2) (w ∘ p i) ∧
            ∀ y ∈ U i, Real.exp (2 * (-(C + ‖l‖ * C))) ≤ (spatialGram (x i) b Ω y).det ∧
              (spatialGram (x i) b Ω y).PosDef


end MMPCheck.Projective
end
