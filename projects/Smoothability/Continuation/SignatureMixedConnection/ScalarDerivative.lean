import Continuation.SignatureInducedConnection.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Original smooth differential as a section of the actual cotangent bundle. -/
namespace DifferentialGeometry.Geometry.Connection.Realization


noncomputable section


open scoped Manifold ContDiff Topology
open _root_.Bundle

section SmoothSections

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_mvfderiv_section (h : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => (TangentSpace I x →L[ℝ] (_root_.Bundle.Trivial M ℝ) x))
        x (mvfderiv (I := I) h x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise (IB := I) (X := M)
  intro v
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h : M → ℝ) := h.contMDiff
  have hmfderiv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id (h : M → ℝ) (mfderiv I 𝓘(ℝ, ℝ) (h : M → ℝ)) x₀) x₀ :=
    hh.contMDiffAt.mfderiv_const (le_refl _)
  have hmfderiv_v : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => inTangentCoordinates I 𝓘(ℝ, ℝ) id (h : M → ℝ)
        (mfderiv I 𝓘(ℝ, ℝ) (h : M → ℝ)) x₀ x v) x₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contMDiff.contMDiffAt).comp x₀ hmfderiv
  convert hmfderiv_v using 1
  ext x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    _root_.Bundle.Trivial.fiberBundle_trivializationAt',
    _root_.Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

end SmoothSections
end
end DifferentialGeometry.Geometry.Connection.Realization
