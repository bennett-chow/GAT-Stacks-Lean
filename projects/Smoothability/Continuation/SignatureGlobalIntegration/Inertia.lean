import Continuation.SignatureGlobalIntegration.Manifold
import Continuation.SignaturePreferredIntegral.Period
import Continuation.SignatureHarmonicClasses.WedgePairing
import Continuation.SignatureSmoothCupComparison.Inertia

/-! The original integral intersection signature is the inertia of the geometric de Rham form. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm DifferentialGeometry.Topology
open IndexTheory IndexTheory.DeRham IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open IndexTheory.SpinCIndex.IntegralRealSmoothHomology
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, Model4)
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M]

/-- The integration map preserves the pairing of arbitrary original degree-two classes. -/
theorem cupPairing_deRhamHom (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (a b : deRhamCohomology (IM := I₄) (M := M) 2) :
    cupPairing (integralRealSmoothHomology I₄ 4 (tangentOrientedIntegralClass o))
        (deRhamHom 2 a) (deRhamHom 2 b) = deRhamTwoFormPairing g o a b := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  have hα : exteriorDerivative α.1 = 0 := α.2
  have hβ : exteriorDerivative β.1 = 0 := β.2
  rw [cupPairing_apply, ← deRhamHom_wedge_two_two α.1 β.1 hα hβ]
  exact (tangentOrientedIntegralClass_topPeriod g o
    ⟨wedge α.1 β.1, exteriorDerivative_wedge_eq_zero hα hβ⟩).trans
    (deRhamTwoFormPairing_closed g o α β).symm

/-- Geometric integration gives an isometry onto the full smooth singular cup pairing. -/
def deRhamTwoFormCupIsometry (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    LinearMap.BilinForm.IsometryEquiv (deRhamTwoFormPairing g o)
      (cupPairing (integralRealSmoothHomology I₄ 4 (tangentOrientedIntegralClass o))) where
  toLinearEquiv := deRhamEquiv I₄ 2
  map_app' := cupPairing_deRhamHom g o

/-- The inertia difference of the geometric pairing on all de Rham H² equals the genuine
integral intersection signature selected by the tangent orientation. -/
theorem intersectionSignature_eq_deRhamTwoFormPairing_inertia [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    let Q := LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)
    intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) =
      (sigPos Q : ℤ) - sigNeg Q := by
  dsimp only
  have ht := intersectionSignature_eq_smoothCupPairing_inertia (tangentOrientedIntegralClass o)
    (tangentOrientedIntegralClass_isFundamental o)
  have he : (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)).Equivalent
      (LinearMap.BilinMap.toQuadraticMap
        (cupPairing (integralRealSmoothHomology I₄ 4 (tangentOrientedIntegralClass o)))) :=
    ⟨(deRhamTwoFormCupIsometry g o).toQuadraticMap⟩
  exact ht.trans (congrArg₂ (fun p n : ℕ => (p : ℤ) - n) he.sigPos_eq.symm
    he.sigNeg_eq.symm)
end Smoothability
