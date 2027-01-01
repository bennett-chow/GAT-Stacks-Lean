/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeFamilyLocalization
import RicciFlow.VolumeDichotomy.RegularityWeakHeatInteriorStatement
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTruncationLimit

/-! # One family indexed by all bounded saturations and compact spacetime tests -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every smooth compact spacetime test supported in the chosen cylinder.
These are not restricted to products of a time test and a spatial test. -/
abbrev RegularityWeakHeatSpacetimeTest (J : Set ℝ) (O : Set M) :=
  {φ : ℝ → M → ℝ //
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ) ∧
    HasCompactSupport (uncurry φ) ∧ tsupport (uncurry φ) ⊆ J ×ˢ O}

/-- The common family tracks all amplitudes `m=n+1` and all compact spacetime
tests before the closed bad-time set is selected. -/
abbrev RegularityWeakHeatSaturatedFamilyIndex (J : Set ℝ) (O : Set M) :=
  ℕ × RegularityWeakHeatSpacetimeTest (E := E) J O

/-- The actual test operator for the fixed reference volume. -/
def regularitySaturatedFamilyTestOperator
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : ℝ → M → ℝ) (z : ℝ × M) : ℝ :=
  deriv (fun t => φ t z.2) z.1 + regularityFixedVolumeAdjoint q (G z.1) (φ z.1) z.2

/-- The true untruncated gradient-energy pairing with a spacetime test. -/
def regularitySaturatedFamilyEnergyTest
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u φ : ℝ → M → ℝ) (z : ℝ × M) : ℝ :=
  normGradSqFun (G z.1) (u z.1) z.2 * φ z.1 z.2

/-- The bounded time sample for an actual compact spacetime test. -/
def regularitySaturatedFamilySample
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    (O : Set M) (n : ℕ) (φ : ℝ → M → ℝ) (t : ℝ) : ℝ :=
  ∫ x in O, regularityValueTruncation ((n : ℝ) + 1) (u t x) * φ t x
    ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q

/-- The literal forced saturated weak source, including the time derivative
of the moving spacetime test and the saturation energy correction. -/
def regularitySaturatedFamilySource
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    (O : Set M) (n : ℕ) (φ : ℝ → M → ℝ) (t : ℝ) : ℝ :=
  ∫ x in O,
    regularityValueTruncation ((n : ℝ) + 1) (u t x) *
      regularitySaturatedFamilyTestOperator q G φ (t, x) -
    regularityValueTruncationSecond ((n : ℝ) + 1) (u t x) *
      regularitySaturatedFamilyEnergyTest G u φ (t, x)
    ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q

/-- Actual samples indexed by the whole common saturated spacetime-test family. -/
def regularitySaturatedFamilySamples
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ) (J : Set ℝ) (O : Set M)
    (i : RegularityWeakHeatSaturatedFamilyIndex (E := E) J O) : ℝ → ℝ :=
  regularitySaturatedFamilySample q u O i.1 i.2.1

/-- Actual forced sources for the same common family and the same test index. -/
def regularitySaturatedFamilySources
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ) (J : Set ℝ) (O : Set M)
    (i : RegularityWeakHeatSaturatedFamilyIndex (E := E) J O) : ℝ → ℝ :=
  regularitySaturatedFamilySource q G u O i.1 i.2.1

/-- The local physical integrability obligations are stated independently of
any weak equation. The two pairings are exactly those in the saturation limit. -/
structure RegularitySaturatedFamilyTestIntegrability
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    (J : Set ℝ) (O : Set M) : Prop where
  measurable_u : AEStronglyMeasurable (uncurry u)
    (((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (J ×ˢ O))
  measurable_operator : ∀ φ : RegularityWeakHeatSpacetimeTest (E := E) J O,
    AEStronglyMeasurable (regularitySaturatedFamilyTestOperator q G φ.1)
      (((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (J ×ˢ O))
  integrable_pairing : ∀ φ : RegularityWeakHeatSpacetimeTest (E := E) J O,
    Integrable (fun z => u z.1 z.2 * regularitySaturatedFamilyTestOperator q G φ.1 z)
      (((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (J ×ˢ O))
  integrable_energy : ∀ φ : RegularityWeakHeatSpacetimeTest (E := E) J O,
    Integrable (regularitySaturatedFamilyEnergyTest G u φ.1)
      (((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (J ×ˢ O))

/-- Compact time support forces the bounded sample to vanish at the two
ends of a containing good gap, without requiring an endpoint norm bound. -/
theorem regularitySaturatedFamilySample_endpoints_zero
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u φ : ℝ → M → ℝ)
    {O : Set M} {a b : ℝ} (hφ : tsupport (uncurry φ) ⊆ Ioo a b ×ˢ O) (n : ℕ) :
    regularitySaturatedFamilySample q u O n φ a = 0 ∧
      regularitySaturatedFamilySample q u O n φ b = 0 := by
  have ha (x : M) : φ a x = 0 := image_eq_zero_of_notMem_tsupport
    (f := uncurry φ) (x := (a, x)) (fun h => (lt_irrefl a) (hφ h).1.1)
  have hb (x : M) : φ b x = 0 := image_eq_zero_of_notMem_tsupport
    (f := uncurry φ) (x := (b, x)) (fun h => (lt_irrefl b) (hφ h).1.2)
  constructor
  · simp only [regularitySaturatedFamilySample, ha, mul_zero, integral_zero]
  · simp only [regularitySaturatedFamilySample, hb, mul_zero, integral_zero]

end RicciFlow.VolumeDichotomy
