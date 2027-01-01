/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarFamilyRegularity
import RicciFlow.Geometry.Manifold.BundleOperations

/-! The actual covector potential Ric# - R Id in reversed adjoint Hodge heat. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection.Realization
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The geometric zeroth-order coefficient of the reversed one-form
adjoint heat equation. -/
def adjointOneFormPotential (g : SmoothRiemannianMetric I M) :
    TensorRSField (I := I) (M := M) ∞ 1 1 := by
  refine ⟨fun x => ricciCovectorFib g x -
    metricScalarAt g x • ContinuousLinearMap.id ℝ (Tensor0SSpace 1 I x), ?_⟩
  apply contMDiff_clm_section_of_pointwise
  intro A
  have h := ((ricciCovectorField g A).contMDiff).sub_section
    ((metricScalar_smooth g).smul_section A.contMDiff)
  change ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
    (fun x => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
      (E := fun y => Tensor0SSpace 1 I y) x
      (ricciCovectorField g A x - metricScalarAt g x • A x)) at h
  simpa only [ricciCovectorField_apply] using! h

/-- The coefficient acts by Ricci precomposition minus scalar curvature. -/
theorem adjointOneFormPotential_apply (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 1 I x) :
    adjointOneFormPotential g x A =
      covariantEndomorphismAction0S A (ricciSharp g x) - metricScalarAt g x • A := rfl

/-- The actual adjoint potential is jointly smooth on the closed Ricci-flow
slab. This regularity is derived from the metric and flow equation. -/
theorem adjointOneFormPotential_jointContMDiffOn_of_flow [BoundarylessManifold I M]
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel 1 1 ℝ E)
        (E := fun x => TensorRSSpace 1 1 I x) q.1
        (adjointOneFormPotential (g q.2) q.1)) (univ ×ˢ S) := by
  have hR := ricciCovectorFib_jointContMDiffOn_of_flow g hS hg hflow
  have hSc := metricScalar_jointContMDiffOn_of_flow g hS hg hflow
  apply contMDiffOn_clm_section_of_apply
  intro A
  have hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × ℝ => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun x => Tensor0SSpace 1 I x) z.1 (A z.1)) (univ ×ˢ S) :=
    A.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h := (hR.clm_bundle_apply hA).sub_bundle (hSc.smul_bundle hA)
  exact h

/-- Reversing the time variable preserves smoothness of the actual adjoint
potential on the corresponding closed interval. -/
theorem adjointOneFormPotential_timeReverse_contMDiffOn [BoundarylessManifold I M]
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, adjointOneFormPotential (g (t - z.2)) z.1⟩ :
        TotalSpace (TensorRSModel 1 1 ℝ E) (fun x => TensorRSSpace 1 1 I x)))
      (univ ×ˢ Icc 0 (t - s)) := by
  have h := adjointOneFormPotential_jointContMDiffOn_of_flow g (uniqueDiffOn_Icc hst) hg hflow
  apply h.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.sub contMDiffOn_snd))
  intro z hz
  exact ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

end RicciFlow.Geometry.Hodge
