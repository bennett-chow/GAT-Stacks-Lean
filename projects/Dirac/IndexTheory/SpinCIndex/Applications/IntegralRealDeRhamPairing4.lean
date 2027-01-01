import IndexTheory.SpinCIndex.Applications.IntegralRealSmoothPairing
import IndexTheory.SpinCIndex.Applications.IntegralPairingExtension4

/-!
# The canonical intersection pairing from supplied-class integration

The actual coefficient comparison with de Rham cohomology preserves the
entire real intersection form once the natural image of the SAME supplied
integral fundamental class has the chosen integration normalization.

The normalization is an explicit input, not a conclusion of coefficient
change or cup-cap compatibility. Its geometric producer remains O01. No
index equation, Chern class, numerical signature, connectedness, nonemptiness,
simple connectivity, definiteness or torsion-free hypothesis is used here.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
open scoped Manifold ContDiff TensorProduct
namespace IndexTheory.SpinCIndex.IntegralRealDeRhamPairing4

local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]

/-- Integration normalization identifies the actual de Rham wedge pairing
with the smooth cup evaluation, for all degree-two classes. -/
theorem deRham_pairing_eq_cup_of_calibration
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (μ : smoothSingularHomology I₄ M 4) (hcal : IsDeRhamFundamentalClass g o μ)
    (a b : deRhamCohomology (IM := I₄) (M := M) 2) :
    deRhamTwoFormPairing g o a b =
      kroneckerPairing I₄ M 4
        (smoothCohomologyCup 2 2 4 rfl (deRhamHom 2 a) (deRhamHom 2 b)) μ := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  change _ = kroneckerPairing I₄ M 4
    (smoothCohomologyCupTwoTwo (deRhamHom 2 (closedFormToDeRham 2 α))
      (deRhamHom 2 (closedFormToDeRham 2 β))) μ
  rw [deRhamCupCompatible α β, hcal (closedWedge α β)]
  exact deRhamTwoFormPairing_closed g o α β

/-- The canonical comparison preserves the full real intersection form.
Only the supplied-class integration normalization remains an input; the
coefficient map and all integral cup-cap comparisons are already proved. -/
theorem integralRealDeRhamEquiv4_pairing_of_calibration
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hcal : IsDeRhamFundamentalClass g o
      (IntegralRealSmoothHomology.integralRealSmoothHomology I₄ 4 u)) :
    ∀ a b, deRhamTwoFormPairing g o
      (IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu a)
      (IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu b) =
        ProSignatureCarrierConsumer.realIntersection u a b := by
  apply Applications.deRham_pairing_eq_of_integral_pairing4 g o u
    (IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu).toLinearMap
  intro x y
  rw [deRham_pairing_eq_cup_of_calibration g o _ hcal]
  change kroneckerPairing I₄ M 4
    (smoothCohomologyCup 2 2 4 rfl
      (deRhamHom 2 (IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu _))
      (deRhamHom 2 (IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu _))) _ = _
  rw [IntegralRealSmoothComparison4.deRhamHom_integralRealDeRhamEquiv4,
    IntegralRealSmoothComparison4.deRhamHom_integralRealDeRhamEquiv4]
  exact IntegralRealSmoothPairing.integralRealSmoothMap_cup_pairing I₄ x y u

end IndexTheory.SpinCIndex.IntegralRealDeRhamPairing4
