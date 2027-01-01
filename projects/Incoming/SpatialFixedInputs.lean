/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAtlasControlInputs
import OriginalStaticSchwarzSources
import OriginalChartMetricOrdersSources

/-! # Scalar and metric bounds for a fixed positive class -/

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

/-- The maximum principle for the positive shift on the original
compact metric has no dependence on its ellipticity constant. -/
def SpatialVelocityCap (g : Met) (l : ℝ) (w z : Sc) (C : ℝ) : Prop :=
  0 < l → (∀ y, ‖z y‖ ≤ C) → (∀ y, ΔG g w y = 2 * (l * w y + z y)) →
    ∀ y, ‖w y‖ ≤ C / l

/-- In the nonlinear equation test at the maximum and minimum
of the potential before estimating any derivative. -/
def SpatialPotentialCap (θ : Form₂) (l : ℝ) (u : Sc) (C : ℝ) : Prop :=
  IsReal11 θ → (∀ y, PosAt θ y) → 0 < l →
    (∀ y, PosAt (spatialMAForm θ u) y) → (∀ y, |spatialLogMap θ l u y| ≤ C) →
    ∀ y, |u y| ≤ C / l ∧ volumeRatio (spatialMAForm θ u) θ y ≤ Real.exp (2 * C)

/-- The prescribed part of the log density is bounded in the
background metric. Keep the other part as a multiple of g. -/
def SpatialRelativeLower [T2Space G] (θ : Form₂) : Prop :=
  ∀ (ht : IsReal11 θ) (pt : ∀ y, PosAt θ y), DifferentialForm.exteriorDerivative θ = 0 →
    let h := metricOfPositiveReal11Form J θ canonicalRealTangentJ_sq ht pt
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l D : ℝ), 0 ≤ l → 0 ≤ D → ∀ u : Sc,
      let Ω := spatialMAForm θ u
      ∀ (ho : IsReal11 Ω) (po : ∀ y, PosAt Ω y),
        let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
        ∀ f : Sc, (∀ y, f y = spatialLogMap θ l u y) →
          (∀ y v, |manifoldDdc J f f.contMDiff y ![v,J y v]| ≤ D * θ y ![v,J y v]) →
          ∀ y v, -l * g.inner y v v - (K + D) * h.inner y v v ≤ ricciTensorBilin g y v v

/-- Static maximum with the same negative source term as in
the shifted scalar equation. -/
def SpatialShiftSchwarz [T2Space G] (h : Met) (l K : ℝ) : Prop :=
  CanonicalKahlerPotential.IsKahler h → 0 ≤ l → 0 ≤ K →
    ∃ P A : ℝ, 0 < P ∧ 1 ≤ A ∧ ∀ (g : Met) (u : Sc) (m : ℝ),
      CanonicalKahlerPotential.IsKahler g →
      (∀ y v, -l * g.inner y v v - K * h.inner y v v ≤ ricciTensorBilin g y v v) →
      (∀ y, m ≤ u y) →
      (∀ y, ΔG g u y ≤ 2 * (Module.finrank ℂ E : ℝ) - 2 * energy g h id y) →
      ∀ y v, h.inner y v v ≤ A * Real.exp (P * (u y - m)) * g.inner y v v

/-- Two metric inequalities for every smooth positive potential
with the stated bounds on its shifted log volume. -/
def SpatialShiftElliptic (θ : Form₂) (l D C : ℝ) : Prop :=
  IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
  0 < l → 0 ≤ D →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : Sc,
      let Ω := spatialMAForm θ u
      (∀ y, PosAt Ω y) → ∀ f : Sc, (∀ y, f y = spatialLogMap θ l u y) →
        (∀ y, |f y| ≤ C) →
        (∀ y v, |manifoldDdc J f f.contMDiff y ![v,J y v]| ≤ D * θ y ![v,J y v]) →
        ∀ y v, θ y ![v,J y v] ≤ A * Ω y ![v,J y v] ∧
          Ω y ![v,J y v] ≤ A * θ y ![v,J y v]

/-- It suffices to control the shifted log map through order three on
the small covering balls. The conclusion includes the enlarged balls. -/
def SpatialAtlasOrder {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (θ : Form₂) (l C : ℝ) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
  (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 → 0 < l → 0 ≤ C →
    ∀ᶠ R : ℝ in atTop, ∀ u : Sc, (∀ y, PosAt (spatialMAForm θ u) y) →
      spatialCoverJets U p 3 (spatialLogMap θ l u) C →
      ∀ i, ∀ y ∈ ball (c i (x i)) (3 * r i), ∀ v : E,
        let g := spatialTensor (x i) (spatialMAForm θ u) y
        ‖v‖ ^ 2 ≤ R * g v v ∧ g v v ≤ R * ‖v‖ ^ 2

/-- The chart enlargement is independent of the approximate
potential. Bound the moving right side after adding the fixed
volume normalization, as well as the fixed background tensor. -/
def SpatialFixedAtlas {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (m : ℕ)
    (θ : Form₂) (z : Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let V := fun i => ball (c i (x i)) (3 * r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
  (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  IsReal11 θ → (∀ y, PosAt θ y) →
    ∃ C : ℝ, 1 ≤ C ∧ (∀ y, ‖z y‖ ≤ C) ∧
      (∀ i, nativeJetBound (V i) C m (fun y => (-2) * z (p i y))) ∧
      (∀ i, nativeJetBound (V i) C m (spatialTensor (x i) θ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ f : G → ℝ, ∀ e ≤ (1 : ℝ),
        spatialCoverJets U p m (fun y => f y - t * z y) e →
        spatialCoverJets U p m f C ∧ (∀ y, |f y| ≤ C) ∧
        ∀ i, nativeJetBound (V i) C m (fun y => f (p i y) + spatialLogVolume (x i) b θ y)

/-- Uniform geometric inputs for each fixed order. The bounds may
depend on the class, shift, atlas, prescribed z and order. -/
def SpatialUniformApplication {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (k : ℕ)
    (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  let c := fun i => chartAt E (x i)
  let U := fun i => ball (c i (x i)) (r i)
  let p := fun i => ((c i).symm : E → G)
  (∀ i, 0 < r i ∧ closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
  (∀ y : G, ∃ i v, v ∈ U i ∧ p i v = y) →
  IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 → 0 < l →
    SpatialUniformData x r b k θ l z


end MMPCheck.Projective
end
