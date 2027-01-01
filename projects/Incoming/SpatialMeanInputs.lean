/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialGainInputs

/-! # Register the original holomorphic disk tests with affine background -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯

open MeasureTheory.RegularMassChart
variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- A disk in the regular open and primitives on its neighborhood.
All maps are total functions, with regularity imposed locally. -/
structure SpatialDiskSeed (Ω : TopologicalSpace.Opens G) (P Y : Form E G 2) where
  γ : ℂ → Ω
  radius : ℝ
  large : 1 < radius
  smooth : ∀ z : ℂ, ‖z‖ < radius → ContMDiffAt IC I ∞ γ z
  hol : ∀ z : ℂ, ‖z‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) (Subtype.val ∘ γ) z
  U : Set G
  op : IsOpen U
  inside : ∀ z : ℂ, ‖z‖ ≤ 1 → (γ z).val ∈ U
  a : G → ℝ
  b : G → ℝ
  sa : ContMDiffOn I 𝓘(ℝ) ∞ a U
  sb : ContMDiffOn I 𝓘(ℝ) ∞ b U
  base : ∀ y ∈ U, ∀ v : E, localDdc a y v (J y v) = P y ![v, J y v]
  slope : ∀ y ∈ U, ∀ v : E, localDdc b y v (J y v) = Y y ![v, J y v]

/-- The affine mean excess in the given primitives. -/
def spatialExcess {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (d : SpatialDiskSeed Ω P Y) (ν : Measure Circle) (t : ℝ) : ℝ :=
  (∫ z : Circle, d.a (d.γ z).val + t * d.b (d.γ z).val ∂ν) -
    (d.a (d.γ 0).val + t * d.b (d.γ 0).val)

/-- Germ equality preserves the Hessian as well as the values. -/
def SpatialCutPrimitive (K U : Set G) (a : G → ℝ) : Prop :=
  IsCompact K → IsOpen U → K ⊆ U → ContMDiffOn I 𝓘(ℝ) ∞ a U →
  ∃ A : Sc, ∀ y ∈ K, ⇑A =ᶠ[𝓝 y] a

/-- Extend from the given neighborhood of the closed unit disk.
The extension is only required to be holomorphic on its interior. -/
def SpatialSmoothDisk {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (d : SpatialDiskSeed Ω P Y) : Prop :=
  ∃ γ : ℂ → Ω, Continuous γ ∧ ContMDiff IC I ∞ (Subtype.val ∘ γ) ∧
    (∀ z : ℂ, ‖z‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) (Subtype.val ∘ γ) z) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → γ z = d.γ z

/-- Smooth representatives are simultaneous for all clock parameters.
No lower bound for the disk derivative is imposed. -/
def SpatialSeedValues {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (d : SpatialDiskSeed Ω P Y) : Prop :=
  ∃ F : ℝ → Sc, ∀ t, ∀ z : ℂ, ‖z‖ ≤ 1 →
    F t (d.γ z).val = d.a (d.γ z).val + t * d.b (d.γ z).val ∧
    ∀ v : E, localDdc (F t) (d.γ z).val v (J (d.γ z).val v) =
      (P + t • Y) (d.γ z).val ![v,J (d.γ z).val v]

/-- Register exactly the given mean, including the full carrier, the
chosen reference scale and the prescribed moving background. -/
def SpatialSeedTest {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (C : RegularMassChart Ω S n) (d : SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (t T : ℝ) : Prop :=
  Continuous C.inclusion → IsProbabilityMeasure ν → ν.IsMulRightInvariant →
  (∀ y, SemiposAt (P + T • Y) y) →
  ∃ m : Real.LeviMean S, m.center = C.inclusion (d.γ 0) ∧
    m.carrier = (C.inclusion ∘ d.γ) '' Metric.closedBall (0 : ℂ) 1 ∧
    m.μ = ν.map (fun z : Circle => C.inclusion (d.γ z)) ∧
    m.background = spatialExcess d ν t ∧ m.scale = spatialExcess d ν T ∧
    LiftedSpatialTest Ω C (P + t • Y) (P + T • Y) m

/-- A common disk index and scale for the entire path. -/
def SpatialAffineMeans {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ)
    (d : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle) (T : ℝ) : Prop :=
  Continuous C.inclusion → IsProbabilityMeasure ν → ν.IsMulRightInvariant →
  (∀ y, SemiposAt (P + T • Y) y) → 0 < T →
  ∃ L : ℝ → Λ → Real.LeviMean S,
    (∀ t i, (L t i).center = C.inclusion ((d i).γ 0) ∧
      (L t i).carrier = (C.inclusion ∘ (d i).γ) '' Metric.closedBall (0 : ℂ) 1 ∧
      (L t i).μ = ν.map (fun z : Circle => C.inclusion ((d i).γ z)) ∧
      (L t i).background = spatialExcess (d i) ν t ∧
      (L t i).scale = spatialExcess (d i) ν T) ∧
    (∀ t, SpatialTests Ω (C.atTime H t) (P + t • Y) (P + T • Y) (L t)) ∧
    ∀ t, L t = fun i => { L T i with
      background := (1 - t / T) * spatialExcess (d i) ν 0 + t / T * (L T i).background }


end MMPCheck.Projective
end
