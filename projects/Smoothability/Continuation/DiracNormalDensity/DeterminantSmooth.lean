import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the finite matrix determinant. -/
noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiff_det {𝕜 R : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing R] [NormedAlgebra 𝕜 R] {n : ℕ∞ω} :
    ContDiff 𝕜 n (det : Matrix ι ι R → R) := by
  change ContDiff 𝕜 n (fun A : Matrix ι ι R => A.det)
  simp_rw [det_apply']
  refine ContDiff.sum fun σ _ => ?_
  exact contDiff_const.mul (contDiff_prod fun i _ =>
    contDiff_pi.mp (contDiff_pi.mp contDiff_id (σ i)) i)

end Matrix
