/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import KltFrameMetric
import PolarizedGram
import ScalarMeasure
import CentralTestsData
import RicciFlow.Analysis.Elliptic.FlatQuadratic

/-! # From the complex chart matrix to the physical volume of an implicit step -/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

open Matrix
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

/-- The row index is the holomorphic slot. The argument of chartValue
is therefore the conjugate of the coordinates of the real tangent vector. -/
def FrameQuadratic (e : Module.Basis ι ℂ E) (g : SmoothRiemannianMetric I G) (x : G)
    (H : Matrix ι ι ℂ) : Prop :=
  ∀ v : E, g.inner x v v = 2 * H.chartValue (star (e.equivFun v))

/-- Both conventions include the factorial. The real metric also has
a factor two for each complex dimension. -/
def ChartTop (g : SmoothRiemannianMetric I G) : Prop :=
  ∀ (x : G) (e : Module.Basis ι ℂ E) (H : Matrix ι ι ℂ),
    H.PosDef → FrameQuadratic e g x H →
    kltCoefficient e g x = (2 : ℝ) ^ d * H.topCoefficient

/-- Fix one physical reference slice u. A common frame at each point
suffices, without any continuity in the choice of frames. -/
def ChartTopVolume {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [T2Space S] [BorelSpace S] (C : RegularMassChart G S d)
    (h g : SmoothRiemannianMetric I G) : Prop :=
  ∀ {Λ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Λ → Real.LeviMean S) (σ μ : Measure G) (r : G → ℝ)
    (P : Set (G → ℝ)) (m : (G → ℝ) → Measure G),
    C.HasStokesModel V A σ P m → C.HasVolumeFrame σ μ r →
  ∀ u ∈ C.regularOutputs A, ∀ v ∈ C.regularOutputs A,
    kahlerVolume h = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (C.volumeSpeed r u x / 2))) →
    (∀ x, ∃ e : Module.Basis ι ℂ E, FrameQuadratic e h x (C.spatialMatrix u x) ∧
      FrameQuadratic e g x (C.spatialMatrix v x)) →
    m v = kahlerVolume g

end MMPCheck.Projective
end
