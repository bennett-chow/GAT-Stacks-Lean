import Continuation.SignatureHodgeSpectrum.Heat

/-! # Finite-dimensional Hodge eigenspaces in degree two

The smooth-core resolvent identity embeds every nonzero shifted eigenspace of
the differential Hodge Laplacian into an eigenspace of the compact resolvent.
The exceptional shift has zero eigenspace by the same inverse identity.
-/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff
open IndexTheory.Analysis

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- Every eigenspace of the actual smooth Hodge Laplacian on two-forms of a
closed oriented four-manifold has finite dimension. -/
theorem metricHodgeLaplacianTwoForm_eigenspace_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (ν : ℝ) :
    FiniteDimensional ℝ (eigenspace (metricHodgeLaplacianTwoForm g o) ν) := by
  let c : ℝ := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  by_cases hc : ν + c = 0
  · have hz : eigenspace (metricHodgeLaplacianTwoForm g o) ν = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro α hα
      change α = 0
      apply smoothFormToAlternatingL2_injective g 2
      have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o α
      rw [mem_eigenspace_iff.mp hα, ← add_smul] at h
      change twoFormCurvatureShiftedResolvent g
        (smoothFormToAlternatingL2 g 2 ((ν + c) • α)) = _ at h
      rw [hc] at h
      have hzα : (0 : ℝ) • α = (0 : DifferentialForm I M 2) := zero_smul ℝ α
      rw [hzα, map_zero, map_zero] at h
      exact h.symm.trans (map_zero _).symm
    rw [hz]
    infer_instance
  · have heig (α : eigenspace (metricHodgeLaplacianTwoForm g o) ν) :
        smoothFormToAlternatingL2 g 2 α ∈
          eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹ := by
      apply mem_eigenspace_iff.mpr
      have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o α
      rw [mem_eigenspace_iff.mp α.property, ← add_smul, map_smul, map_smul] at h
      calc
        twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
            (ν + c)⁻¹ • ((ν + c) • twoFormCurvatureShiftedResolvent g
              (smoothFormToAlternatingL2 g 2 α)) := (inv_smul_smul₀ hc _).symm
        _ = (ν + c)⁻¹ • smoothFormToAlternatingL2 g 2 α :=
          congrArg (fun u => (ν + c)⁻¹ • u) h
    let J : eigenspace (metricHodgeLaplacianTwoForm g o) ν →ₗ[ℝ]
        eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹ :=
      ((smoothFormToAlternatingL2 g 2).comp
        (eigenspace (metricHodgeLaplacianTwoForm g o) ν).subtype).codRestrict _ heig
    let : FiniteDimensional ℝ
        (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹) :=
      twoFormCurvatureShiftedResolvent_eigenspace_finiteDimensional g _
    apply FiniteDimensional.of_injective J
    intro α β h
    apply Subtype.ext
    exact smoothFormToAlternatingL2_injective g 2 (congrArg Subtype.val h)

/-- The space of actual smooth harmonic two-forms on a closed oriented
four-manifold has finite dimension. -/
theorem metricHodgeLaplacianTwoForm_ker_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker := by
  rw [← Module.End.eigenspace_zero (metricHodgeLaplacianTwoForm g o)]
  exact metricHodgeLaplacianTwoForm_eigenspace_finiteDimensional g o 0

end IndexTheory
