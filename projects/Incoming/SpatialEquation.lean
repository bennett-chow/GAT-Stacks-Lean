/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialHorizontalInputs

/-! # Recovering the chart equation from the physical flow -/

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


local notation "Sc" => C^∞⟮I, G; ℝ⟯

open MeasureTheory.RegularMassChart
open private smooth_chart from CompactJet
open private positive_frame from SpatialCoefficients

omit [T2Space G] [CompactSpace G] in
/-- Use both Hessian directions to identify the Hermitian matrix of
a physical slice, even at the initial clock. -/
theorem spatial_slice (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E Ω 2)
    (g : SmoothRiemannianMetric I Ω) (u : Ω → ℝ) :
    SpatialSlice Ω C e A g u := by
  rintro chart symm herm ⟨hu, form⟩
  have smooth (x : Ω) : ContDiffAt ℝ ∞ (u ∘ C.chart x) 0 := by
    rw [show C.chart x = _ from funext (chart x).1]
    exact smooth_chart x (e x) u hu
  obtain ⟨_, eq⟩ := centered_levi C A e chart u smooth
  refine ⟨smooth, fun x => positive_frame g x (e x) _ ((symm x).add
    (Real.chartLevi_isHermitian _ _ _)) ?_⟩
  intro v
  refine Eq.trans ?_ (eq x v)
  rw [← form]
  exact ((canonicalFundamentalForm_apply g herm x v (J x v)).trans (herm x v v)).symm

omit [CompactSpace G] in
/-- Speed is recovered from the physical volume identity only at
positive clocks. No such identity at zero enters the initial jet. -/
theorem spatial_equation (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ)
    (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (σ : Measure Ω) (b : ℝ)
    (φ d : ℝ → Ω → ℝ) (Q : ℝ → SmoothRiemannianMetric I Ω) :
    SpatialEquation Ω C H e A χ h W σ b φ d Q := by
  unfold SpatialEquation
  intro K μ center₀ symm₀ slices pos cw mk volume hb times path law
  obtain ⟨h₀, hu, form⟩ := path 0 ⟨le_rfl, hb⟩
  rw [zero_smul, add_zero] at form
  obtain ⟨sm, def₀⟩ := spatial_slice Ω C e A (Q 0) (φ 0) center₀ symm₀ h₀ ⟨hu, form⟩
  have jet (t : ℝ) (ht : t ∈ Ioo 0 b) :=
    spatial_slice Ω (C.atTime H t) e (A + t • χ) (Q t) (φ t) (slices t ht).1
      (slices t ht).2.2 (path t ⟨ht.1.le, ht.2⟩).1 (path t ⟨ht.1.le, ht.2⟩).2
  refine ⟨⟨fun t ht => (jet t ht).1, fun t ht => (jet t ht).2, ?_⟩,
    sm, fun x => (def₀ x).posSemidef⟩
  intro t ht x
  have cont : Continuous (d t) := by
    exact times.speeds.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
  have out := (spatial_frame Ω (C.atTime H t) e (A + t • χ) h W σ (slices t ht).1
    (slices t ht).2.1 pos cw mk volume).2 (Q t) (φ t) (d t) (path t ⟨ht.1.le, ht.2⟩).1
    (jet t ht).1 (jet t ht).2 (path t ⟨ht.1.le, ht.2⟩).2 cont (law t ht)
  exact congrFun out x


end MMPCheck.Projective
end
