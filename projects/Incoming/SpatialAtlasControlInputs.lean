/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialVelocityInputs
import SpatialLogInputs
import OriginalBallAtlasSources

/-! # From chart bounds to finite approximation of the original log equation -/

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

/-- Transfer the fixed matrix step through the derivative frame of
the chart. The determinant and relative trace use the same basis. -/
def SpatialChartStep (b : Frame) (k : ℕ) (L a : ℝ) : Prop :=
  0 < a → ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ (x : G) (U : Set E), IsOpen U → U ⊆ (chartAt E x).target →
    ∀ (Ω V : Form₂), IsReal11 Ω → (∀ y, PosAt Ω y) → IsReal11 V →
      nativeJetBound U L k (spatialGram x b Ω) →
      nativeJetBound U L k (spatialGram x b V) →
      (∀ y ∈ U, a ≤ (spatialGram x b Ω y).det ∧ (spatialGram x b Ω y).PosDef) →
      let p := ((chartAt E x).symm : E → G)
      (∀ y ∈ U, ∀ v, -C * Ω (p y) ![v, J (p y) v] ≤ V (p y) ![v, J (p y) v]) ∧
      ∀ s ∈ Ioc (0 : ℝ) δ, (∀ y, PosAt (Ω + s • V) y) →
        nativeJetBound U (C * s ^ 2) k
          ((fun y => Real.log (volumeRatio (Ω + s • V) Ω y) - s * relTrace Ω V y) ∘ p)

/-- Data for the correction bound on a fixed regular atlas. The
current potential and the velocity need only size estimates beyond
the given data and the two-sided metric estimate in SpatialJetData. -/
def SpatialUniformData {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (k : ℕ)
    (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let V := fun i => ball (c i (x i)) (2 * r i)
  let p := fun i => ((c i).symm : E → G)
  ∃ R C : ℝ, 1 ≤ R ∧ (∀ i, ‖b i‖ ≤ R) ∧ 1 ≤ C ∧
    (∀ i, nativeJetBound (V i) C (k + 3) (fun y => (-2) * z (p i y))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Sc,
      let Ω := spatialMAForm θ u
      ∀ (ho : IsReal11 Ω) (po : ∀ y, PosAt Ω y),
        let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
        ∀ e ∈ Icc (0 : ℝ) 1,
          spatialCoverJets U p (k + 3) (fun y => spatialLogMap θ l u y - t * z y) e →
          (∀ i, SpatialJetData (x i) b (r i) l R C (k + 3) θ θ Ω u
            (spatialLogMap θ l u ∘ p i)) ∧
          ∀ w : Sc, (∀ y, ΔG g w y = 2 * (l * w y + z y)) → ∀ y, ‖w y‖ ≤ C

/-- Realization of the correction estimate at this fixed order. -/
def SpatialAtlasControl {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (k : ℕ)
    (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
  (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  0 ≤ l → SpatialUniformData x r b k θ l z →
    SpatialCorrectionControl θ l z (spatialCoverJets U p (k + 3))

/-- Both approximation and the higher potential bounds hold for
the same witness. The constant precedes the desired tolerance. -/
def SpatialAtlasApproximation {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (k : ℕ)
    (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
  (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 → 0 < l →
    SpatialUniformData x r b k θ l z →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ τ : ℝ, 0 < τ → ∃ (u : Sc) (e : ℝ),
      (∀ y, PosAt (spatialMAForm θ u) y) ∧ e ∈ Icc 0 τ ∧
      spatialCoverJets U p (k + 3) (fun y => spatialLogMap θ l u y - z y) e ∧
      spatialCoverJets U p (k + 3 + 2) u L ∧
      ∀ y, |spatialLogMap θ l u y - z y| ≤ τ


end MMPCheck.Projective
end
