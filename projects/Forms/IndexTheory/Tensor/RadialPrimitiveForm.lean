import IndexTheory.Tensor.RadialTopFormPrimitive

/-! # A smooth primitive for a variable top-degree coefficient -/
noncomputable section
open Module Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Integral
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

/-- The actual radial primitive of a smooth scalar coefficient times a
constant top form. The coefficient is integrated along the radial segment. -/
def radialPrimitive (A : E [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) : DifferentialForm 𝓘(ℝ,E) E n :=
  ofContDiff (fun x => radialIntegral n f x • A.curryLeft x) (by
    have hF : ContDiff ℝ ∞ (radialIntegral n f) := contDiffOn_univ.mp
      (contDiffOn_radialIntegral (⊤ : ℕ∞) n isOpen_univ (convex_univ.starConvex (mem_univ 0)) hf.contDiffOn)
    exact hF.smul A.curryLeft.contDiff)

/-- The radial primitive differentiates to the original variable top form. -/
theorem exteriorDerivative_radialPrimitive
    (hdim : finrank ℝ E = n+1) (A : E [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    exteriorDerivative (radialPrimitive A f hf) =
      ofContDiff (fun x => f x • A) (hf.smul contDiff_const) := by
  ext x v
  rw [radialPrimitive,exteriorDerivative_ofContDiff_apply]
  have hF := hasFDerivAt_radialIntegral n isOpen_univ
    (convex_univ.starConvex (mem_univ (0:E))) (hf.of_le (by simp)).contDiffOn (mem_univ x)
  rw [ContinuousAlternatingMap.extDeriv_smul_radial hdim A hF.differentiableAt,
    fderiv_radialIntegral_self_add n isOpen_univ
      (convex_univ.starConvex (mem_univ (0:E))) (hf.of_le (by simp)).contDiffOn (mem_univ x)]
  rfl

end DifferentialGeometry.DifferentialForm
