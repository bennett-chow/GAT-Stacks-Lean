import Continuation.SpinCCompatibility.Donor.NativeDirac4

/-! Literal donor geometric regularity contract. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle
open scoped Manifold ContDiff

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- Geometric smoothness of the actual frame sections and actual connection
components. There is no connection/Dirac output-smoothness field. -/
structure SpinCFrameRegularity4 : Prop where
  frame_smooth : ∀ (i : ι) (a : Fin 4),
    ContMDiffOn I I.tangent ∞ (fun x =>
      (⟨x, ((q i x).toContinuousLinearEquiv g).symm 
        (EuclideanSpace.single a 1)⟩ : TangentBundle I M))
      (C.baseSet i)
  tangent_smooth : ∀ (i : ι) (a : Fin 4),
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      (fun x => A.tangentForm i x
        (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i)
  determinant_smooth : ∀ (i : ι) (a : Fin 4),
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => A.determinantForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i)


end Manifold
end
end IndexTheory.Index.Spin4
