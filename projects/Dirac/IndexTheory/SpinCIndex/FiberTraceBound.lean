import IndexTheory.SpinCIndex.FiberKernelTrace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Uniform complex fiber trace bounds

The estimate uses the complex rank and the operator norm of the same original
fiber endomorphism. It does not introduce a real trace or double the index.
-/

noncomputable section

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- The ordinary finite complex trace is bounded by complex rank times the
operator norm, including the zero-dimensional fiber. -/
theorem norm_finiteComplexTrace_le (T : F →L[ℂ] F) :
    ‖finiteComplexTrace T‖ ≤ (Module.finrank ℂ F : ℝ) * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℂ F
  rw [finiteComplexTrace_apply, LinearMap.trace_eq_sum_inner T.toLinearMap b]
  calc
    _ ≤ ∑ j, ‖inner ℂ (b j) (T (b j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (Module.finrank ℂ F), ‖T‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hinner := norm_inner_le_norm (𝕜 := ℂ) (b j) (T (b j))
      simp only [b.orthonormal.norm_eq_one, one_mul] at hinner
      have hop := T.le_opNorm (b j)
      simpa only [b.orthonormal.norm_eq_one, mul_one] using hinner.trans hop
    _ = _ := by simp

/-- The real part of the same complex trace has the same rank bound. -/
theorem abs_re_finiteComplexTrace_le (T : F →L[ℂ] F) :
    |(finiteComplexTrace T).re| ≤ (Module.finrank ℂ F : ℝ) * ‖T‖ :=
  (Complex.abs_re_le_norm _).trans (norm_finiteComplexTrace_le T)

end ContinuousLinearMap

namespace IndexTheory.SpinCIndex

variable {Fp Fm : Type*}
  [NormedAddCommGroup Fp] [InnerProductSpace ℂ Fp] [FiniteDimensional ℂ Fp]
  [NormedAddCommGroup Fm] [InnerProductSpace ℂ Fm] [FiniteDimensional ℂ Fm]

/-- Chiral complex traces have a uniform error bound using the sum of complex
ranks. For rank-two chiral spinors the coefficient is four, not eight. -/
theorem abs_re_chiralTrace_sub_le (Tp : Fp →L[ℂ] Fp) (Tm : Fm →L[ℂ] Fm) :
    |(ContinuousLinearMap.finiteComplexTrace Tp).re -
      (ContinuousLinearMap.finiteComplexTrace Tm).re| ≤
      (Module.finrank ℂ Fp : ℝ) * ‖Tp‖ + (Module.finrank ℂ Fm : ℝ) * ‖Tm‖ :=
  (abs_sub _ _).trans (add_le_add
    (ContinuousLinearMap.abs_re_finiteComplexTrace_le Tp)
    (ContinuousLinearMap.abs_re_finiteComplexTrace_le Tm))

end IndexTheory.SpinCIndex
