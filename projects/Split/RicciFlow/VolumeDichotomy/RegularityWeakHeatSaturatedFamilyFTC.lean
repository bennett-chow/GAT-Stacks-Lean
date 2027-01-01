/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSaturatedFamilyBasic

/-! # Good-gap FTC annihilates the forced saturated spacetime source -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The raw tested L¹ pairing and tested energy already imply integrability
of both saturated terms; these are not weak-equation assumptions. -/
theorem regularitySaturatedFamily_terms_integrable
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u A W : X → ℝ)
    (hu : AEStronglyMeasurable u μ) (hA : AEStronglyMeasurable A μ)
    (hpair : Integrable (fun x => u x * A x) μ) (hW : Integrable W μ) (n : ℕ) :
    Integrable (fun x => regularityValueTruncation ((n : ℝ) + 1) (u x) * A x) μ ∧
      Integrable (fun x => regularityValueTruncationSecond ((n : ℝ) + 1) (u x) * W x) μ := by
  constructor
  · apply hpair.norm.mono'
      ((((regularityValueTruncation_contDiff ((n : ℝ) + 1)).continuous).comp_aestronglyMeasurable
        hu).mul hA)
    exact ae_of_all _ (fun x => by
      simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (regularityValueTruncation_abs_le_input (m := (n : ℝ) + 1)
          (by positivity) (u x)) (abs_nonneg (A x)))
  · apply (hW.norm.const_mul (2 / ((n : ℝ) + 1))).mono'
      (((regularityValueTruncationSecond_continuous ((n : ℝ) + 1)).comp_aestronglyMeasurable
        hu).mul hW.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
        mul_le_mul_of_nonneg_right
          (regularityValueTruncationSecond_abs_le (m := (n : ℝ) + 1)
            (by positivity) (u x)) (abs_nonneg (W x)))

/-- Product Fubini for the literal forced source. Both spacetime terms are
integrable data, and no row-integrability assumption is inserted. -/
theorem regularitySaturatedFamily_integral_source
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {F G : ℝ × X → ℝ} {O : Set X} {a b : ℝ} (hab : a ≤ b)
    (hF : Integrable F (((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ O)))
    (hG : Integrable G (((volume : Measure ℝ).prod μ).restrict (Ioo a b ×ˢ O))) :
    (∫ t in a..b, ∫ x in O, F (t, x) - G (t, x) ∂μ) =
      (∫ z in Ioo a b ×ˢ O, F z ∂((volume : Measure ℝ).prod μ)) -
        ∫ z in Ioo a b ×ˢ O, G z ∂((volume : Measure ℝ).prod μ) := by
  have hprod : Integrable (fun z => F z - G z)
      ((volume.restrict (Ioo a b)).prod (μ.restrict O)) := by
    rw [Measure.prod_restrict]
    exact hF.sub hG
  calc
    _ = ∫ t in Ioo a b, ∫ x in O, F (t, x) - G (t, x) ∂μ := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    _ = ∫ z in Ioo a b ×ˢ O, F z - G z ∂((volume : Measure ℝ).prod μ) := by
      rw [← Measure.prod_restrict]
      exact (integral_prod _ hprod).symm
    _ = _ := integral_sub hF hG

section Manifold
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual forced source is interval integrable from the separately
stated physical test integrability. Product Fubini gives the row integral on
the open gap; both time endpoints are null and need no slice L¹ premise. -/
theorem regularitySaturatedFamilySource_intervalIntegrable
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {O : Set M} {c d : ℝ} (hcd : c ≤ d)
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo c d) O)
    (n : ℕ) (φ : RegularityWeakHeatSpacetimeTest (E := E) (Ioo c d) O) :
    IntervalIntegrable (regularitySaturatedFamilySource q G u O n φ.1) volume c d := by
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M q
  have : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have : SigmaFinite ν := inferInstance
  let μ := ((volume : Measure ℝ).prod ν).restrict (Ioo c d ×ˢ O)
  obtain ⟨hi, hj⟩ := regularitySaturatedFamily_terms_integrable μ (uncurry u)
    (regularitySaturatedFamilyTestOperator q G φ.1)
    (regularitySaturatedFamilyEnergyTest G u φ.1) hint.measurable_u
    (hint.measurable_operator φ) (hint.integrable_pairing φ) (hint.integrable_energy φ) n
  have hprod : Integrable (fun z : ℝ × M =>
      regularityValueTruncation ((n : ℝ) + 1) (u z.1 z.2) *
        regularitySaturatedFamilyTestOperator q G φ.1 z -
      regularityValueTruncationSecond ((n : ℝ) + 1) (u z.1 z.2) *
        regularitySaturatedFamilyEnergyTest G u φ.1 z)
      ((volume.restrict (Ioo c d)).prod (ν.restrict O)) := by
    rw [Measure.prod_restrict]
    exact hi.sub hj
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr
  change Integrable (fun t => ∫ x in O,
    regularityValueTruncation ((n : ℝ) + 1) (u t x) *
      regularitySaturatedFamilyTestOperator q G φ.1 (t, x) -
    regularityValueTruncationSecond ((n : ℝ) + 1) (u t x) *
      regularitySaturatedFamilyEnergyTest G u φ.1 (t, x) ∂ν)
    (volume.restrict (Ioo c d))
  exact hprod.integral_prod_left

/-- Family-index form of source interval integrability. The enclosing family
may have a larger time domain; only this test's actual support is localized. -/
theorem regularitySaturatedFamilySources_intervalIntegrable
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {J : Set ℝ} {O : Set M} {c d : ℝ} (hcd : c ≤ d)
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo c d) O)
    (i : RegularityWeakHeatSaturatedFamilyIndex (E := E) J O)
    (hi : tsupport (uncurry i.2.1) ⊆ Ioo c d ×ˢ O) :
    IntervalIntegrable (regularitySaturatedFamilySources q G u J O i) volume c d := by
  let φ : RegularityWeakHeatSpacetimeTest (E := E) (Ioo c d) O :=
    ⟨i.2.1, i.2.2.1, i.2.2.2.1, hi⟩
  exact regularitySaturatedFamilySource_intervalIntegrable q G u hcd hint i.1 φ

/-- Testing the true good-gap FTC at both endpoints annihilates the forced
saturated weak source for an arbitrary compact spacetime test. -/
theorem regularitySaturatedFamily_forced_identity_of_gap_FTC
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u φ : ℝ → M → ℝ)
    {O : Set M} {a b : ℝ} (hab : a ≤ b)
    (hφ : tsupport (uncurry φ) ⊆ Ioo a b ×ˢ O)
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo a b) O)
    (hφsmooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ))
    (hφcompact : HasCompactSupport (uncurry φ))
    (n : ℕ)
    (hFTC : (∫ t in a..b, regularitySaturatedFamilySource q G u O n φ t) =
      regularitySaturatedFamilySample q u O n φ b -
        regularitySaturatedFamilySample q u O n φ a) :
    let μ := ((volume : Measure ℝ).prod
      (riemannianVolumeMeasure 𝓘(ℝ, E) M q)).restrict (Ioo a b ×ˢ O)
    (∫ z, regularityValueTruncation ((n : ℝ) + 1) (u z.1 z.2) *
      regularitySaturatedFamilyTestOperator q G φ z ∂μ) =
      ∫ z, regularityValueTruncationSecond ((n : ℝ) + 1) (u z.1 z.2) *
        regularitySaturatedFamilyEnergyTest G u φ z ∂μ := by
  intro μ
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M q
  have : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have : SigmaFinite ν := inferInstance
  let Φ : RegularityWeakHeatSpacetimeTest (E := E) (Ioo a b) O :=
    ⟨φ, hφsmooth, hφcompact, hφ⟩
  obtain ⟨hi, hj⟩ := regularitySaturatedFamily_terms_integrable μ (uncurry u)
    (regularitySaturatedFamilyTestOperator q G φ)
    (regularitySaturatedFamilyEnergyTest G u φ) hint.measurable_u
    (hint.measurable_operator Φ) (hint.integrable_pairing Φ) (hint.integrable_energy Φ) n
  have hfub := regularitySaturatedFamily_integral_source ν hab hi hj
  obtain ⟨ha, hb⟩ := regularitySaturatedFamilySample_endpoints_zero q u φ hφ n
  rw [ha, hb, sub_self] at hFTC
  change (∫ t in a..b, ∫ x in O,
    regularityValueTruncation ((n : ℝ) + 1) (u t x) *
      regularitySaturatedFamilyTestOperator q G φ (t, x) -
    regularityValueTruncationSecond ((n : ℝ) + 1) (u t x) *
      regularitySaturatedFamilyEnergyTest G u φ (t, x) ∂ν) = 0 at hFTC
  apply sub_eq_zero.mp
  exact hfub.symm.trans hFTC

end Manifold
end RicciFlow.VolumeDichotomy
