import IndexTheory.SpinCIndex.Applications.ComplexAngularCovector
import IndexTheory.SpinCIndex.Applications.DeterminantTotalSpaceGeometry4
import IndexTheory.Tensor.ModelForms
import IndexTheory.SpinCIndex.Applications.CotangentExterior

/-! A fixed smooth complementary angular form on the complex model fiber, independent of any base, bundle, connection or index. Its negative exterior derivative is the model curvature form; positive integral normalization is a separate theorem. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry FiberBundle
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexCutoffForm
open DeterminantTotalSpaceGeometry4 ComplexAngularCovector

/-- The same scalar radial cutoff, now on the actual complex model fiber. -/
def radialCutoff (z : ℂ) : ℝ := normSquareCutoff (‖z‖ ^ 2)

theorem radialCutoff_contDiff : ContDiff ℝ ∞ radialCutoff :=
  normSquareCutoff.contDiff.comp (contDiff_norm_sq ℂ)

theorem radialCutoff_eventually_one : radialCutoff =ᶠ[𝓝 (0 : ℂ)] fun _ => 1 := by
  have hlim := (contDiff_norm_sq ℂ (n := ∞)).continuous.continuousAt.tendsto (x := (0 : ℂ))
  have hnear := (tendsto_order.1 hlim).2 1 (by norm_num)
  filter_upwards [hnear] with z hz
  apply normSquareCutoff.one_of_mem_closedBall
  change dist (‖z‖ ^ 2) (0 : ℝ) ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  exact le_of_lt hz

/-- The smooth global complementary angular covector, with its actual value at zero. -/
def complementaryCovector (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 - radialCutoff z) • angularCovector z

theorem complementaryCovector_contDiff : ContDiff ℝ ∞ complementaryCovector := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [radialCutoff_eventually_one] with z hz
    change (1 - radialCutoff z) • angularCovector z = 0
    rw [hz, sub_self, zero_smul]
  · exact (contDiffAt_const.sub radialCutoff_contDiff.contDiffAt).smul
      (angularCovector_contDiffAt hz)

/-- Fixed smooth one-form on C, independent of any base, bundle or connection. -/
def complementaryForm : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1 :=
  DifferentialForm.ofContDiff
    (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (complementaryCovector z))
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp complementaryCovector_contDiff)

theorem complementaryForm_apply (z : ℂ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) z) :
    complementaryForm z v = (1 - radialCutoff z) * angularCovector z (v 0) := rfl

/-- The fixed model two-form whose normalization remains to be proved. -/
def curvatureForm : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 :=
  -DifferentialForm.exteriorDerivative complementaryForm

theorem curvatureForm_apply (z v w : ℂ) :
    curvatureForm z ![v,w] =
      -(fderiv ℝ complementaryCovector z v w - fderiv ℝ complementaryCovector z w v) := by
  have hd := DifferentialForm.exteriorDerivative_ofContDiff_apply
    (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (complementaryCovector y))
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp complementaryCovector_contDiff) z
  have hv := congrArg (fun L => L ![v,w]) hd
  change DifferentialForm.exteriorDerivative complementaryForm z ![v,w] = _ at hv
  have he := hv.trans (CotangentExterior.extDeriv_covector complementaryCovector z v w)
  exact (congrArg (fun t : ℝ => (-1 : ℝ) * t) he).trans (by ring)


end IndexTheory.SpinCIndex.ComplexCutoffForm
