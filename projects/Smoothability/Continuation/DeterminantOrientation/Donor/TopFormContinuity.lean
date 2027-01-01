import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Topology.Instances.Matrix

/-! Original finite-dimensional continuity proof for top alternating forms. -/
noncomputable section
open Set Module
namespace DifferentialGeometry.ContinuousAlternatingMap
variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem continuous_topForm (hm : finrank ℝ E = m) (η : E [⋀^Fin m]→ₗ[ℝ] ℝ) :
    Continuous η := by
  let b := finBasisOfFinrankEq ℝ E hm
  rw [η.eq_smul_basis_det b]
  change Continuous (fun v => η b * b.det v)
  apply continuous_const.mul
  change Continuous (fun v : Fin m → E => b.det v)
  simp only [Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).comp
    (b.equivFun.toContinuousLinearEquiv.continuous.comp (continuous_apply j))

end DifferentialGeometry.ContinuousAlternatingMap
