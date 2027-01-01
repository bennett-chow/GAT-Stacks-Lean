/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLaw

/-! # The regular chart equation from a compact smooth step -/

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

variable [T2Space G] [CompactSpace G]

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
variable {ι : Type*} [Fintype ι]

variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- Complete the scalar part of the same approximation using the
actual chart maps and the physical volume frame. -/
theorem spatial_interior (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E G 2) (A' : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc)
    (τ : ℝ) (v : S → ℝ) (V : ℕ → S → ℝ)
    (L : Λ → Real.LeviMean S) (σ : Measure Ω) (W : Ω → ℝ) :
    SpatialInterior Ω C e A A' h D a q δ g u r τ v V L σ W := by
  unfold SpatialInterior
  rintro μ chart symm agree hh nn pos w frame ⟨J₀, cover, m, θ, reg, ext, cap, high⟩
    small lim old kg form mass same ⟨b, bound⟩ ⟨K, U, patches, margins⟩
  have law := spatial_law Ω C e A A' h D a q δ g u r τ v V chart symm agree hh nn pos
    small lim old kg form mass same
  have weight : (fun x : Ω => spatialDensity D a q 0 x.val) = W := by
    funext x
    simp only [spatialDensity, add_zero, w x]
  rw [weight] at law
  refine ⟨?_, J₀, cover, m, θ, K, U, -b, b, spatialLog Ω e h W, reg, ext, cap, high,
    frame.measurable, frame.density, patches, ?_, margins, law⟩
  · intro x
    let c := extChartAt I x
    let p := (e x).equivFun.symm.toContinuousLinearEquiv.toHomeomorph
    have eq : C.chart x = c.symm ∘ ((fun z => c x + z) ∘ p) := funext (chart x).1
    rw [eq, ← Filter.map_map, ← Filter.map_map, p.map_nhds_eq, show p 0 = 0 from map_zero
      (e x).equivFun.symm, map_add_left_nhds_zero]
    simpa only [show range (I : E → E) = univ from range_id, nhdsWithin_univ]
      using map_extChartAt_symm_nhdsWithin_range («I» := I) x
  · rintro j _ ⟨x, rfl⟩
    rw [← same j x]
    exact abs_le.mp (bound j x.val)


end MMPCheck.Projective
end
