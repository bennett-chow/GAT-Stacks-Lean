import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Coordinate and pullback formulas for actual cotangent exterior differentiation.
The formulas use genuine chart and Frechet derivatives in arbitrary model dimension. -/

noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.CotangentExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual inverse-chart pullback of a covector field, without a chosen global frame. -/
def chartCovector (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (a : M) (z : E) : E →L[ℝ] ℝ :=
  (α ((extChartAt I a).symm z)).comp
    (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z)

theorem extDeriv_covector (b : E → E →L[ℝ] ℝ) (x X Y : E) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (b y))
      x ![X,Y] = fderiv ℝ b x X Y - fderiv ℝ b x Y X := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  change extDeriv (fun y => L (b y)) x ![X,Y] = _
  change (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (L ∘ b) x)) ![X,Y] = _
  rw [L.comp_fderiv]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, L, sub_eq_add_neg]
  rfl

/-- Antisymmetric derivative of an actual smooth pullback, including the
second-derivative cancellation. -/
theorem alternatingDerivative_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : F → F →L[ℝ] ℝ} {f : E → F} {x : E}
    (hb : DifferentiableAt ℝ b (f x)) (hf : ContDiffAt ℝ ∞ f x) (X Y : E) :
    fderiv ℝ (fun y => (b (f y)).comp (fderiv ℝ f y)) x X Y -
      fderiv ℝ (fun y => (b (f y)).comp (fderiv ℝ f y)) x Y X =
    fderiv ℝ b (f x) (fderiv ℝ f x X) (fderiv ℝ f x Y) -
      fderiv ℝ b (f x) (fderiv ℝ f x Y) (fderiv ℝ f x X) := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have he := extDeriv_pullback («ω» := fun y => L (b y))
    (L.differentiableAt.comp (f x) hb) hf (by simp)
  have hfun : (fun y => (L (b (f y))).compContinuousLinearMap (fderiv ℝ f y)) =
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        ((b (f y)).comp (fderiv ℝ f y))) := by
    funext y
    ext v
    rfl
  rw [hfun] at he
  have hv := congrArg (fun c => c ![X,Y]) he
  rw [extDeriv_covector] at hv
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hv
  have hvectors : (fderiv ℝ f x) ∘ ![X,Y] = ![fderiv ℝ f x X, fderiv ℝ f x Y] := by
    funext i
    fin_cases i <;> rfl
  rw [hvectors] at hv
  change _ = extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ
    (0 : Fin 1) (b y)) (f x) ![fderiv ℝ f x X, fderiv ℝ f x Y] at hv
  rw [extDeriv_covector] at hv
  exact hv

private theorem coordinate_one_pullback
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (α x)))
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target) :
    (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) a
      ⟨(extChartAt I a).symm z, DifferentialForm.ofCotangent α hα ((extChartAt I a).symm z)⟩).2 =
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (chartCovector α a z) := by
  ext v
  rw [continuousAlternatingMap_trivializationAt_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, DifferentialForm.ofCotangent_apply]
  have hy : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, I.range_eq_univ, mfderivWithin_univ,
    (extChartAt I a).right_inv hz]
  rfl

/-- Exterior differentiation at a chart center is the antisymmetric derivative
of the actual inverse-chart covector, in any real model dimension. -/
theorem exteriorDerivative_ofCotangent_center [BoundarylessManifold I M]
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (α x)))
    (x : M) (X Y : TangentSpace I x) :
    DifferentialForm.exteriorDerivative (DifferentialForm.ofCotangent α hα) x ![X,Y] =
      fderiv ℝ (chartCovector α x) (extChartAt I x x)
        (tangentSpaceModelContinuousLinearEquiv (I := I) x X)
        (tangentSpaceModelContinuousLinearEquiv (I := I) x Y) -
      fderiv ℝ (chartCovector α x) (extChartAt I x x)
        (tangentSpaceModelContinuousLinearEquiv (I := I) x Y)
        (tangentSpaceModelContinuousLinearEquiv (I := I) x X) := by
  have he := DifferentialForm.exteriorDerivative_localRepresentation
    (DifferentialForm.ofCotangent α hα) (mem_extChartAt_source (I := I) x)
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hg : (fun y : E =>
      (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt I x).symm y, DifferentialForm.ofCotangent α hα ((extChartAt I x).symm y)⟩).2)
      =ᶠ[𝓝 (extChartAt I x x)]
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (chartCovector α x y)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    exact coordinate_one_pullback α hα x hy
  rw [hg.extDeriv_eq] at he
  have hv := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L ![tangentSpaceModelContinuousLinearEquiv (I := I) x X,
      tangentSpaceModelContinuousLinearEquiv (I := I) x Y]) he
  rw [extDeriv_covector] at hv
  rw [continuousAlternatingMap_trivializationAt_apply] at hv
  have ht (v : TangentSpace I x) :
      (trivializationAt E (TangentSpace I) x).symmL ℝ x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) = v := by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
    exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v
  have hvectors : ((trivializationAt E (TangentSpace I) x).symmL ℝ x) ∘
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x X,
        tangentSpaceModelContinuousLinearEquiv (I := I) x Y] = ![X,Y] := by
    funext i
    fin_cases i <;> exact ht _
  simpa only [DifferentialForm.exteriorDerivative_apply,
    DifferentialForm.exteriorDerivativeAt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hvectors] using hv

end IndexTheory.SpinCIndex.CotangentExterior
