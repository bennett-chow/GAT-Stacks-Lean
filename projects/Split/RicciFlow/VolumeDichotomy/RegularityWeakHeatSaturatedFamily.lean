/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSaturatedFamilyFTC

/-! # All bounded spacetime-test saturations recover the raw weak heat equation -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Passing through every `m=n+1` saturation gives the raw distributional
equation on every compact spacetime test. Local L¹ and the physical pairing
integrability are separate inputs from the forced weak equations. -/
theorem regularitySaturatedFamily_distributional_heat_of_forced_identities
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {J : Set ℝ} {O : Set M}
    (hloc : LocallyIntegrableOn (uncurry u) (J ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    (hint : RegularitySaturatedFamilyTestIntegrability q G u J O)
    (hforced : ∀ φ : RegularityWeakHeatSpacetimeTest (E := E) J O, ∀ n : ℕ,
      let μ := ((volume : Measure ℝ).prod
        (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (J ×ˢ O)
      (∫ z, regularityValueTruncation ((n : ℝ) + 1) (u z.1 z.2) *
        regularitySaturatedFamilyTestOperator q G φ.1 z ∂μ) =
        ∫ z, regularityValueTruncationSecond ((n : ℝ) + 1) (u z.1 z.2) *
          regularitySaturatedFamilyEnergyTest G u φ.1 z ∂μ) :
    DistributionalHeatEquationOn q G u J O := by
  refine ⟨hloc, ?_⟩
  intro φ hφsmooth hφcompact hφsupport
  let Φ : RegularityWeakHeatSpacetimeTest (E := E) J O :=
    ⟨φ, hφsmooth, hφcompact, hφsupport⟩
  let μ := ((volume : Measure ℝ).prod
    (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (J ×ˢ O)
  have hzero := weak_heat_integral_eq_zero_of_all_saturations μ (uncurry u)
    (regularitySaturatedFamilyTestOperator q G φ)
    (regularitySaturatedFamilyEnergyTest G u φ) hint.measurable_u
    (hint.measurable_operator Φ) (hint.integrable_pairing Φ) (hint.integrable_energy Φ)
    (hforced Φ)
  exact hzero

/-- An endpoint FTC for the concrete saturated family is an end-user
criterion for the ordinary raw spacetime weak equation. Compact support
annihilates both endpoint samples; integrability remains independent data. -/
theorem regularitySaturatedFamily_distributional_heat_of_endpoint_FTC
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {a b : ℝ} {O : Set M} (hab : a ≤ b)
    (hloc : LocallyIntegrableOn (uncurry u) (Ioo a b ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo a b) O)
    (hFTC : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo a b) O,
      (∫ t in a..b, regularitySaturatedFamilySources q G u (Ioo a b) O i t) =
        regularitySaturatedFamilySamples q u (Ioo a b) O i b -
          regularitySaturatedFamilySamples q u (Ioo a b) O i a) :
    DistributionalHeatEquationOn q G u (Ioo a b) O := by
  apply regularitySaturatedFamily_distributional_heat_of_forced_identities q G u hloc hint
  intro φ n
  apply regularitySaturatedFamily_forced_identity_of_gap_FTC q G u φ.1 hab
    φ.2.2.2 hint φ.2.1 φ.2.2.1 n
  exact hFTC (n, φ)

/-- The endpoint FTC of the actual saturated family on a common good gap
annihilates every forced saturated spacetime source, and the saturation limit
then gives the raw distributional heat equation on that whole open cylinder.
No fixed-spatial-test density argument or joint smoothness of `u` is assumed. -/
theorem regularitySaturatedFamily_distributional_heat_on_good_gap
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {A B a b : ℝ} {O : Set M} {S : Set (Ioo A B)}
    (ha : a ∈ Ioo A B) (hb : b ∈ Ioo A B) (hab : a < b)
    (hgap : Disjoint (Subtype.val '' S) (Ioo a b))
    (hgood : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      WeakHeatTimeGapFTCOff
        (regularitySaturatedFamilySamples q u (Ioo A B) O i)
        (regularitySaturatedFamilySources q G u (Ioo A B) O i) S)
    (hloc : LocallyIntegrableOn (uncurry u) (Ioo a b ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo a b) O) :
    DistributionalHeatEquationOn q G u (Ioo a b) O := by
  apply regularitySaturatedFamily_distributional_heat_of_forced_identities q G u hloc hint
  intro φ n
  have hsupport : tsupport (uncurry φ.1) ⊆ Ioo A B ×ˢ O := by
    intro z hz
    have hh := φ.2.2.2 hz
    exact ⟨⟨ha.1.trans hh.1.1, hh.1.2.trans hb.2⟩, hh.2⟩
  let Φ : RegularityWeakHeatSpacetimeTest (E := E) (Ioo A B) O :=
    ⟨φ.1, φ.2.1, φ.2.2.1, hsupport⟩
  have hFTC := hgood (n, Φ) a ha b hb hab hgap
  apply regularitySaturatedFamily_forced_identity_of_gap_FTC q G u φ.1 hab.le
    φ.2.2.2 hint φ.2.1 φ.2.2.1 n
  exact hFTC

end RicciFlow.VolumeDichotomy
