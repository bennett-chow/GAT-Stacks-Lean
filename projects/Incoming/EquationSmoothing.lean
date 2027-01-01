/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CompactJet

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


variable {d : ℕ} {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℂ F] [T2Space B] in
/-- The sequence satisfying the compact Monge–Ampère equation itself
witnesses the metric approximation required at a regular node. -/
theorem equation_smoothing (Ω : TopologicalSpace.Opens G)
    (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A' : Form E Ω 2) (V : ℕ → S → ℝ)
    (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2)
    (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (q : C^∞⟮I, G; ℝ⟯)
    (u r : ℕ → C^∞⟮I, G; ℝ⟯) (l c M : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B) :
    EquationSmoothing Ω C e A' V b h A A₀ t χ a δ g q u r l c M k f := by
  intro chart agree same D hm L
  obtain ⟨_, err, step, lim⟩ :=
    equation_estimate b h A A₀ t χ a δ g q u r l c M k f D hm L
  refine ⟨l, l, 2 * c, 2 * (n : ℝ), M, g, fun j => u j, err, L.rate.le, L.rate.le,
    mul_pos two_pos L.scale, by positivity, hm, step, lim, fun x => ?_⟩
  obtain ⟨H, pair⟩ := frame_realization h D.ref.1 x.val (e x)
  refine ⟨fun j => C.background x + δ j • H, ?_, Eventually.of_forall fun j => ?_⟩
  · simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := C.background x)).add (D.small.smul_const H)
  exact compact_jet Ω C e A A' h (g j) (u j) (V j) (δ j) chart agree (same j)
    D.ref.1 (D.kahler j).1 (D.formula j) x H pair

end MMPCheck.Projective
end
