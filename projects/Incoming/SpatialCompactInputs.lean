/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialFixedInputs
import DifferentialGeometry.Analysis.Calculus.Compactness.EventuallyBounded
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # One sequence for the smooth limit of the positive corrections -/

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

/-- Directional bounds in all unit directions give precisely an
operator norm bound for the iterated Fréchet derivative. -/
def SpatialIteratedBound : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (k : ℕ) (C : ℝ),
    IsOpen U → 0 ≤ C → ∀ f : X → F, nativeJetBound U C k f →
      ∀ y ∈ U, ‖iteratedFDeriv ℝ k f y‖ ≤ C

/-- One subsequence for the finitely many charts and all orders.
The start of a bound can depend on the order. -/
def SpatialSimultaneous {N : ℕ} (U : Fin N → Set E) (F : Fin N → ℕ → E → ℝ) : Prop :=
  (∀ i, IsOpen (U i)) →
  (∀ i j, ContDiffOn ℝ ∞ (F i j) (U i)) →
  (∀ i k, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, nativeJetBound (U i) C k (F i j)) →
    ∃ (φ : ℕ → ℕ) (f : Fin N → E → ℝ), StrictMono φ ∧
      ∀ i, ContDiffOn ℝ ∞ (f i) (U i) ∧
        MapCInfConvergenceOnCompacts (U i) (fun j => F i (φ j)) (f i)

/-- Use the full sequence of errors tending to zero, with
ellipticity independent of the approximation order. -/
def SpatialRegularSequence {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ)
    (θ : Form₂) (l : ℝ) (z : Sc) (u : ℕ → Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ j y, PosAt (spatialMAForm θ (u j)) y) ∧
  (∀ y, Tendsto (fun j => spatialLogMap θ l (u j) y) atTop (𝓝 (z y))) ∧
  (∃ R : ℝ, 1 ≤ R ∧ ∀ j i, ∀ y ∈ U i, ∀ v : E, ‖v‖ ^ 2 ≤
    R * spatialTensor (x i) (spatialMAForm θ (u j)) y v v) ∧
  ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, spatialCoverJets U p k (u j) C

/-- Select the j-th approximation at order j + 3. Recover
uniform bounds by reapplying each fixed order to the entire tail. -/
def SpatialMakeSequence {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ)
    (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
  (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 → 0 < l →
    ∃ u : ℕ → Sc, SpatialRegularSequence x r θ l z u

/-- Identify the single global scalar and all its chart limits
using the values at the same points, including on overlaps. -/
def SpatialGlueLimit {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (u : ℕ → Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, U i ⊆ (c i).target) → (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  (∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, spatialCoverJets U p k (u j) C) →
    ∃ (φ : ℕ → ℕ) (v : Sc), StrictMono φ ∧
      (∀ y, Tendsto (fun j => u (φ j) y) atTop (𝓝 (v y))) ∧
      ∀ i, MapCInfConvergenceOnCompacts (U i) (fun j => u (φ j) ∘ p i) (v ∘ p i)

/-- The local order passes to the limit before taking logarithms.
The physical volume ratio is evaluated in the same derivative frame. -/
def SpatialChartLimit (x : G) (U : Set E) (θ : Form₂) (u : ℕ → Sc) (v : Sc) : Prop :=
  let c := chartAt E x
  let p := (c.symm : E → G)
  IsOpen U → U ⊆ c.target → IsReal11 θ → (∀ y, PosAt θ y) →
  DifferentialForm.exteriorDerivative θ = 0 →
  (∀ j y, PosAt (spatialMAForm θ (u j)) y) →
  (∃ R : ℝ, 1 ≤ R ∧ ∀ j, ∀ y ∈ U, ∀ a : E, ‖a‖ ^ 2 ≤
    R * spatialTensor x (spatialMAForm θ (u j)) y a a) →
  MapCInfConvergenceOnCompacts U (fun j => u j ∘ p) (v ∘ p) →
    ∀ y ∈ U, PosAt (spatialMAForm θ v) (p y) ∧
      Tendsto (fun j => volumeRatio (spatialMAForm θ (u j)) θ (p y)) atTop
        (𝓝 (volumeRatio (spatialMAForm θ v) θ (p y)))

/-- Exact solution on the given positive class in its own units. -/
def SpatialExactShift (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 → 0 < l →
    ∃ u : Sc, (∀ y, PosAt (spatialMAForm θ u) y) ∧
      ∀ y, volumeRatio (spatialMAForm θ u) θ y = Real.exp (l * u y + z y)


end MMPCheck.Projective
end
