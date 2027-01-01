/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSmoothingSections
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointaxes
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingDomination

/-! # The smoothing envelope for the prescribed crossing equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential

open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold

local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

open Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- A standard unit disk with a local measure bound. Only the active
sections need coordinate slots. -/
def SectionDisk {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] (μ : Measure Z)
    (t : Z → ι → ℝ) (m : ℕ) (x : Z) : Prop :=
  let K := closedBall (0 : Fin m → ℂ) 1
  ∃ (W : Set Z) (φ : (Fin m → ℂ) → Z) (N : ℕ)
    (I : Finset ι) (j : ι → Fin m) (u : ι → (Fin m → ℂ) → ℝ),
    IsOpen W ∧ x ∈ W ∧ Measurable φ ∧ μ.restrict W ≤ N • (polydiskArea (Fin m)).map φ ∧
    ContinuousOn φ K ∧ Set.InjOn j (I : Set ι) ∧
    (∀ i ∈ I, ContinuousOn (u i) K ∧ ∀ z ∈ K, 0 < u i z ∧ t (φ z) i = u i z * ‖z (j i)‖ ^ 2) ∧
    ∀ i ∉ I, ∀ z ∈ K, 0 < t (φ z) i

/-- The same original section weights supply the envelope for every
positive regularization scale in the sequence. -/
def AxisSmoothing (h : SmoothRiemannianMetric II G) (d : ℕ) (t : G → ι → ℝ)
    (a : ι → ℝ) (b : G → ℝ) (δ : ℕ → ℝ) : Prop :=
  let ν := vol h
  let μ := (ν univ)⁻¹ • ν
  Module.finrank ℂ E = d + 2 → nativeDiscPointAxes E t →
  (∀ i, -1 < a i) → Continuous b → (∀ x, 0 < b x) →
  (∀ j, δ j ∈ Ioc (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  HasKltSmoothing μ (fun j x => b x * ∏ i, (t x i + δ j) ^ a i)
    (fun x => b x * ∏ i, t x i ^ a i)

end MMPCheck.Projective
end
