import Continuation.DeterminantTransgression.Donor.SuppliedCurvatureClass
import Continuation.DeterminantComparison.NamedImageVanishing

/-! Named Chern-class vanishing for compatible connections on the actual Spin determinant line. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProSuppliedTransgressionConsumer
open IndexTheory.SpinCIndex.ProSuppliedCurvatureClassConsumer
open IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open scoped Manifold ContDiff TensorProduct

namespace Smoothability.SpinSpinCCompatibility
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)
  (A : SpinCConnectionForms4 (spinCCocycle c))
  (RA : SpinCFrameRegularity4 A s.metric (metricCoframe c))

/-- The actual normalized form of any compatible connection on this line is exact. -/
theorem suppliedFirstChernForm_isExact_of_spin :
    DifferentialForm.isExact
      (suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
        (contMDiffOn_metricCoframe_symm c) A RA) := by
  have h := suppliedFirstChernForm_sub_isExact s.metric (metricCoframe c)
    (spinCCocycle_matchesCoframes c) (contMDiffOn_metricCoframe_symm c)
    A (spinCConnectionForms c) RA (spinCFrameRegularity c)
  rw [suppliedFirstChernForm_eq_zero c, sub_zero] at h
  exact h

/-- The original de Rham class vanishes for every compatible connection on the Spin line. -/
theorem suppliedFirstChernForm_deRham_eq_zero_of_spin :
    closedFormToDeRham 2
      ⟨suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
        (contMDiffOn_metricCoframe_symm c) A RA,
       suppliedFirstChernForm_isClosed s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
        (contMDiffOn_metricCoframe_symm c) A RA⟩ = 0 :=
  (suppliedFirstChernForm_deRham_eq s.metric (metricCoframe c)
    (spinCCocycle_matchesCoframes c) (contMDiffOn_metricCoframe_symm c)
    A (spinCConnectionForms c) RA (spinCFrameRegularity c)).trans
      (suppliedFirstChernForm_closedFormToDeRham_eq_zero c)

/-- The same original integral class has the correct image for every compatible connection. -/
theorem determinantFirstChernClass_integralRealSmoothMap_eq_deRhamHom_of_spin :
    integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c)) =
      IndexTheory.DeRham.deRhamHom 2
        (closedFormToDeRham 2
          ⟨suppliedFirstChernForm s.metric (metricCoframe c) (spinCCocycle_matchesCoframes c)
            (contMDiffOn_metricCoframe_symm c) A RA,
           suppliedFirstChernForm_isClosed s.metric (metricCoframe c)
            (spinCCocycle_matchesCoframes c) (contMDiffOn_metricCoframe_symm c) A RA⟩) := by
  rw [determinantFirstChernClass_integralRealSmoothMap_eq_zero,
    suppliedFirstChernForm_deRham_eq_zero_of_spin, map_zero]

end Smoothability.SpinSpinCCompatibility
