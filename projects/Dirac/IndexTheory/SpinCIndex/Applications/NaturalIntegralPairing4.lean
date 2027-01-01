import IndexTheory.SpinCIndex.Applications.IntegralPositiveFundamentalClass4

/-!
# Pairing and integration from the actual unsquared coefficient images

The forward coefficient map is fixed before choosing a fundamental class.
These adapters let a natural integral Chern producer state its image directly
in smooth singular cohomology. Positive calibration supplies the original
local-generator predicate and the actual integration normalization of the
same u. No characteristic class or index identity is constructed or assumed.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
open scoped Manifold ContDiff TensorProduct
namespace IndexTheory.SpinCIndex.NaturalIntegralPairing4
open IntegralRealSmoothComparison4 IntegralPositiveFundamentalClass4
open IntegralTangentChartOrientation4 IntegralRealDeRhamPairing4
open ProSignatureCarrierConsumer

local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]

/-- A de Rham image identity is exactly the identity under the original
forward coefficient map. No injectivity of integral realification is used. -/
theorem integralRealDeRhamEquiv4_eq_iff_natural_image
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (a : ℝ ⊗[ℤ] IntegralH2 M) (α : deRhamCohomology (IM := I₄) (M := M) 2) :
    integralRealDeRhamEquiv4 u hu a = α ↔
      integralRealSmoothMap I₄ a = deRhamHom 2 α := by
  constructor
  · intro h
    rw [← h, deRhamHom_integralRealDeRhamEquiv4]
  · intro h
    apply (deRhamEquiv I₄ (M := M) 2).injective
    change deRhamHom 2 (integralRealDeRhamEquiv4 u hu a) = deRhamHom 2 α
    rw [deRhamHom_integralRealDeRhamEquiv4]
    exact h

/-- The actual unsquared images of two integral classes determine their
integrated de Rham pairing, for the same positively calibrated u. -/
theorem deRham_pairing_eq_intersection_of_natural_images4
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (hcal : IntegralTangentChartCalibration4 o u)
    (a b : IntegralH2 M) (α β : deRhamCohomology (IM := I₄) (M := M) 2)
    (ha : integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] a) = deRhamHom 2 α)
    (hb : integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] b) = deRhamHom 2 β) :
    deRhamTwoFormPairing g o α β = (intersectionForm u a b : ℝ) := by
  have hu := isFundamentalClass4_of_integralTangentChartCalibration4 o u hcal
  have hα := (integralRealDeRhamEquiv4_eq_iff_natural_image u hu _ α).mpr ha
  have hβ := (integralRealDeRhamEquiv4_eq_iff_natural_image u hu _ β).mpr hb
  rw [← hα, ← hβ, integralRealDeRhamEquiv4_pairing_of_calibration g o u hu
    (isDeRhamFundamentalClass_of_integralTangentChartCalibration4 g o u hcal),
    realIntersection_tmul]
  simp

/-- Evaluate the actual wedge of two closed forms from their unsquared
natural coefficient images; no numerical integration comparison is a premise. -/
theorem integral_wedge_eq_intersection_of_natural_images4
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (hcal : IntegralTangentChartCalibration4 o u)
    (a b : IntegralH2 M)
    (α β : (exteriorDerivativeLinearMap (IM := I₄) (M := M) 2).ker)
    (ha : integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] a) =
      deRhamHom 2 (closedFormToDeRham 2 α))
    (hb : integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] b) =
      deRhamHom 2 (closedFormToDeRham 2 β)) :
    integralTopForm g o ((α : DifferentialForm I₄ M 2) ∧
      (β : DifferentialForm I₄ M 2)) = (intersectionForm u a b : ℝ) := by
  rw [← deRhamTwoFormPairing_closed g o α β]
  exact deRham_pairing_eq_intersection_of_natural_images4 g o u hcal a b _ _ ha hb

end IndexTheory.SpinCIndex.NaturalIntegralPairing4
