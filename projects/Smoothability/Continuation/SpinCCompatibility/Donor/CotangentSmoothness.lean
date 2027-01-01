import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Donor regularity of the derivative as an actual cotangent section. -/

namespace IndexTheory.Index.Spin4.DeterminantConnection4.Helpers
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem contMDiffAt_mvfderiv_hom
    {f : M → ℂ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, mvfderiv I f y⟩ :
        TotalSpace (E →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hf.mfderiv_const (m := ∞) (by simp)
  convert h using 1
  ext y v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

end
end IndexTheory.Index.Spin4.DeterminantConnection4.Helpers
