/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import EquationEstimate
import SmoothedNodeInputs

/-! # Matching the same smoothed metrics to the interior jets -/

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
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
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


/-- Supply the coordinate matrix of the auxiliary metric in an arbitrary
basis at a single point. No choice of a continuous frame is needed. -/
def FrameRealization (h : SmoothRiemannianMetric I G) : Prop :=
  CanonicalKahler.Hermitian h → ∀ (x : G) (e : Module.Basis κ ℂ E),
    ∃ H : Matrix κ κ ℂ, FrameQuadratic e h x H

/-- The compact potential need agree with the scalar approximant only
on the regular open. The background matrices include the thickening. -/
def CompactJet (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E G 2) (A' : Form E Ω 2)
    (h g : SmoothRiemannianMetric I G) (u : C^∞⟮I, G; ℝ⟯) (V : S → ℝ) (δ : ℝ) : Prop :=
  CenteredChart C A' e → (∀ x : Ω, ∀ v : E,
    A x.val ![v,J x.val v] = A' x ![v,J x v]) →
  (∀ x : Ω, u x.val = V (C.inclusion x)) → CanonicalKahler.Hermitian h →
  CanonicalKahler.Hermitian g → canonicalFundamentalForm g =
    (A + δ • canonicalFundamentalForm h) + manifoldDdc J u u.contMDiff →
  ∀ (x : Ω) (H : Matrix κ κ ℂ), FrameQuadratic (e x) h x.val H →
    FrameQuadratic (e x) g x.val (C.jetMatrix x V (C.background x + δ • H))

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Deliver the metric portion of the existing single-step consumer
using the very same V as in the scalar approximation. -/
def EquationSmoothing (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A' : Form E Ω 2) (V : ℕ → S → ℝ)
    (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2)
    (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (q : C^∞⟮I, G; ℝ⟯)
    (u r : ℕ → C^∞⟮I, G; ℝ⟯) (l c M : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B) : Prop :=
  CenteredChart C A' e → (∀ x : Ω, ∀ v : E,
    A x.val ![v,J x.val v] = A' x ![v,J x v]) →
  (∀ j, ∀ x : Ω, u j x.val = V j (C.inclusion x)) →
  CompactStep b h A t χ δ g u M → 0 ≤ M →
  SmoothingEquation h A A₀ t χ a δ g q u r l c k f →
  MetricSmoothing Ω C e k f V

end MMPCheck.Projective
end
