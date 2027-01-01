import IndexTheory.SpinCIndex.Applications.ComplexCutoffDensity
import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration

/-! The actual fixed complex curvature form gives a class in the existing smooth real relative cohomology of the complex plane and its radius-two exterior. Closedness and exterior vanishing are proved; equality with the positive integral Thom class is separate. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexCutoffRelativeClass
open ComplexCutoffForm ComplexCutoffDensity DeterminantTotalSpaceGeometry4
open IndexTheory.DeRham RelativeSmoothIntegration

/-- The actual radius-two open exterior in the complex model fiber. -/
def exterior : TopologicalSpace.Opens ℂ :=
  ⟨{z | 2 < ‖z‖}, isOpen_lt continuous_const continuous_norm⟩

theorem radialCutoff_eq_zero_of_norm (z : ℂ) (hz : 2 < ‖z‖) : radialCutoff z = 0 := by
  apply normSquareCutoff.zero_of_le_dist
  change 4 ≤ dist (‖z‖ ^ 2) (0 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem curvatureForm_vanishes_exterior : ∀ z ∈ exterior, curvatureForm z = 0 := by
  intro z hz
  have hρ : radialCutoff =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [exterior.isOpen.mem_nhds hz] with w hw
    exact radialCutoff_eq_zero_of_norm w hw
  have hd : fderiv ℝ radialCutoff z = 0 :=
    hρ.fderiv_eq.trans (by simp)
  have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hz)
  ext v
  have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  erw [curvatureForm_apply_off_zero z hn, hd]
  change (0 : ℝ) * _ - 0 * _ = 0
  ring

theorem curvatureForm_isClosed : DifferentialForm.exteriorDerivative curvatureForm = 0 := by
  change (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓘(ℝ, ℂ)) (M := ℂ) 2)
    (-DifferentialForm.exteriorDerivative complementaryForm) = 0
  rw [map_neg]
  change -DifferentialForm.exteriorDerivative
    (DifferentialForm.exteriorDerivative complementaryForm) = 0
  rw [DifferentialForm.exteriorDerivative_sq, neg_zero]

/-- The fixed normalized flat curvature form in the EXISTING relative smooth cohomology. -/
def curvatureRelativeClass : relCohomology 𝓘(ℝ, ℂ) ℂ (exterior : Set ℂ) 2 :=
  integrationClass _ 2 curvatureForm curvatureForm_vanishes_exterior curvatureForm_isClosed

end IndexTheory.SpinCIndex.ComplexCutoffRelativeClass
