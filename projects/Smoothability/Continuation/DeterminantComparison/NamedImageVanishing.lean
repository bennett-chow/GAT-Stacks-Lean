import Continuation.DeterminantComparison.Donor.IntegralRealSmoothComparison4
import Continuation.DeterminantComparison.Integration.SimplexIntegral
import Continuation.DeterminantComparison.Donor.NamedClosedness
import Continuation.DeterminantCurvature.NamedFormVanishing
import Continuation.DeterminantThom.NamedChernVanishing

/-! The original unsquared integral/de Rham comparison on actual induced Spin geometry. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff TensorProduct
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer

namespace Smoothability.SpinSpinCCompatibility
local notation "V4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

omit [I.Boundaryless] [T2Space M] in
/-- The original named integral Chern class has zero image under the original coefficient map. -/
theorem determinantFirstChernClass_integralRealSmoothMap_eq_zero :
    integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c)) = 0 := by
  rw [determinantFirstChernClass_eq_zero, TensorProduct.tmul_zero, map_zero]

/-- The actual supplied closed Chern form represents zero in the original de Rham cohomology. -/
theorem suppliedFirstChernForm_closedFormToDeRham_eq_zero :
    closedFormToDeRham 2
      ⟨suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
        (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c),
       suppliedFirstChernForm_isClosed s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
        (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c)
        (spinCFrameRegularity c)⟩ = 0 := by
  have h : (⟨suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c),
     suppliedFirstChernForm_isClosed s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
      (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c)⟩ :
      (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) = 0 :=
    Subtype.ext (suppliedFirstChernForm_eq_zero c)
  rw [h, map_zero]

/-- The exact unsquared comparison hypothesis for the same original determinant and connection. -/
theorem determinantFirstChernClass_integralRealSmoothMap_eq_deRhamHom :
    integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c)) =
    IndexTheory.DeRham.deRhamHom 2
      (closedFormToDeRham 2
        ⟨suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
          (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c) (spinCFrameRegularity c),
         suppliedFirstChernForm_isClosed s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
          (contMDiffOn_metricCoframe_symm c) (spinCConnectionForms c)
          (spinCFrameRegularity c)⟩) := by
  rw [determinantFirstChernClass_integralRealSmoothMap_eq_zero,
    suppliedFirstChernForm_closedFormToDeRham_eq_zero, map_zero]

end Smoothability.SpinSpinCCompatibility
