import Continuation.SignatureCovariantTensor.ModelDifferential
import Continuation.SignatureCovariantTensor.ConnectionFormula

/-! Intrinsic differentiation of the original tensor model on moving arguments. -/

noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.TensorLieDeriv
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional 𝕜 E] in
private theorem mvfderiv_apply_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(𝕜, F) f x)
    (X : TangentSpace I x) :
    mvfderiv I f x X =
      fderivWithin 𝕜 (fun y => f ((extChartAt I x).symm y)) (range I)
        (extChartAt I x x) X := by
  unfold mvfderiv
  rw [hf.mfderiv]
  rfl

theorem mvfderiv_tensor0SModel_eval_slots {s : ℕ}
    {α : M → Tensor0SModel s 𝕜 E} {V : Fin s → M → E} {x : M}
    (hα : MDifferentiableAt I 𝓘(𝕜, Tensor0SModel s 𝕜 E) α x)
    (hV : ∀ a, MDifferentiableAt I 𝓘(𝕜, E) (V a) x) (X : TangentSpace I x) :
    mvfderiv I (fun p => α p (fun a => V a p)) x X =
      mvfderiv I α x X (fun a => V a x) +
        ∑ a, α x (Function.update (fun b => V b x) a (mvfderiv I (V a) x X)) := by
  have hp : MDifferentiableAt I 𝓘(𝕜, 𝕜) (fun p => α p (fun a => V a p)) x := by
    exact DifferentiableAt.comp_mdifferentiableAt
      (f := fun p : M => (α p, fun a => V a p))
      (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry
        (α x, fun a => V a x)).differentiableAt
      (hα.prodMk_space (mdifferentiableAt_pi_space.mpr hV))
  rw [mvfderiv_apply_chart hp, mvfderiv_apply_chart hα]
  simp_rw [mvfderiv_apply_chart (hV _)]
  have hα' := hα.differentiableWithinAt_writtenInExtChartAt
  have hV' (a : Fin s) := (hV a).differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, Function.comp_def, ext_chart_model_space_apply] at hα' hV'
  have hr : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have h := fderivWithin_tensor0SModel_eval_slots
    (fun y => α ((extChartAt I x).symm y))
    (fun a y => V a ((extChartAt I x).symm y)) (range I) (extChartAt I x x) X
    hα' hV' (I.uniqueDiffOn _ hr)
  simpa only [extChartAt_to_inv] using h

end DifferentialGeometry.TensorLieDeriv
