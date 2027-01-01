/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialUniformInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

/-! # Chart data for the physical smoothing sequence -/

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

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open FCapacityPotentialRicciFlow
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "κ" => Fin (Module.finrank ℂ E)
local notation "Met" => SmoothRiemannianMetric I G
local notation "ω" => canonicalFundamentalForm

variable [T2Space G] [CompactSpace G]

/-- Only a physical lower bound and a local upper bound for
the volume ratio enter the metric estimates. -/
def SpatialPhysicalOrder (x : G) (U : Set E) (h : Met) (g : ℕ → Met) : Prop :=
  let c := chartAt E x
  IsCompact (closure U) → closure U ⊆ c.target →
  CanonicalKahlerPotential.IsKahler h → (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∃ a : ℝ, 0 < a ∧ ∀ j, ∀ y ∈ c.symm '' U, ∀ v : E,
    a * h.inner y v v ≤ (g j).inner y v v) →
  (∃ D : ℝ, ∀ j, ∀ z ∈ U, volumeRatio (ω (g j)) (ω h) (c.symm z) ≤ D) →
  ∀ᶠ R : ℝ in atTop, ∀ j, ∀ z ∈ U, ∀ v : E,
    let G₀ := spatialTensor x (ω (g j))
    ‖v‖ ^ 2 ≤ R * G₀ z v v ∧ G₀ z v v ≤ R * ‖v‖ ^ 2

/-- A single fixed positive step on a regular patch of the compact
manifold. The equation is stated for the actual physical density.
No chart upper metric estimate or derivative bound is assumed. -/
def SpatialPhysicalGain (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (T : (κ → ℂ) → Ω) (s l : ℝ) (A : Form₂) (h : Met)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (g : ℕ → Met) (u r : ℕ → Sc) : Prop :=
  let c := chartAt E x.val
  let U := ball (c x.val) (3 * s)
  0 < s → closure U ⊆ c.target → 0 ≤ l →
  (∀ z, T z = (extChartAt I x).symm (extChartAt I x x + e.equivFun.symm z)) →
  IsClosedReal11 A → CanonicalKahlerPotential.IsKahler h →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  (∀ z ∈ closure U, ∀ i, 0 < D i (c.symm z)) →
  (∃ f w : E → ℝ, ∀ᶠ j in atTop, ∀ z ∈ U, r j (c.symm z) = f z + δ j * w z) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∀ j, ω (g j) = A + δ j • ω h + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j y, volumeRatio (ω (g j)) (ω h) y =
    Real.exp (l * (u j y - r j y) + q y + ∑ i, a i * Real.log (δ j + D i y))) →
  (∃ B : ℝ, ∀ j y, |u j y| ≤ B) →
  (∃ b : ℝ, 0 < b ∧ ∀ j, ∀ y ∈ c.symm '' U, ∀ v : E,
    b * h.inner y v v ≤ (g j).inner y v v) →
  ∃ V : Set (κ → ℂ), IsOpen V ∧ 0 ∈ V ∧ Real.HasInteriorGain V (fun j z => u j (T z).val)


end MMPCheck.Projective
end
