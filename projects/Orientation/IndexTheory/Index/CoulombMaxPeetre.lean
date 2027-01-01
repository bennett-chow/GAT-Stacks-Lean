import IndexTheory.Index.CompactErrorEstimate
import Mathlib.Tactic.Linter
noncomputable section
open scoped NNReal
namespace IndexTheory.Index.CoulombMaxPeetre
/-- Assemble a proved three-norm estimate using the unchanged max norm on
the first-order output product. -/
theorem from_three_norms {E Z W V : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup Z]
    [NormedAddCommGroup W] [NormedAddCommGroup V]
    (δ : E → Z) (d : E → W) (j : E → V)
    (h : ∃ K : ℝ, 0<K ∧ ∀ x, ‖x‖≤K*(‖δ x‖+‖d x‖+‖j x‖)) :
    ∃ K : ℝ, 0<K ∧ ∀ x, ‖x‖≤K*(‖(δ x,d x)‖+‖j x‖) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨2*K,mul_pos (by norm_num) hK,?_⟩
  intro x
  have hδ := mul_le_mul_of_nonneg_left (norm_fst_le (δ x,d x)) hK.le
  have hd := mul_le_mul_of_nonneg_left (norm_snd_le (δ x,d x)) hK.le
  have hx := h x
  nlinarith [mul_nonneg hK.le (norm_nonneg (j x))]

/-- Functional-analytic consequences of a proved original max-product
estimate and compact inclusion. Actual geometry is instantiated downstream. -/
theorem consequences {E Z W V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : E →L[ℝ] (Z×W)) (J : E →L[ℝ] V) (hJ : IsCompactOperator J)
    (h : ∃ K : ℝ, 0<K ∧ ∀ x, ‖x‖≤K*(‖D x‖+‖J x‖)) :
    FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set (Z×W)) ∧
      ∃ K : ℝ≥0, AntilipschitzWith K (D.domRestrict D.kerᗮ) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨finiteDimensional_ker_of_compact_error D J hJ ⟨K,hK.le⟩ h,
    isClosed_range_of_compact_error D J hJ ⟨K,hK.le⟩ h,
    antilipschitz_ker_orthogonal_of_compact_error D J hJ ⟨K,hK.le⟩ h⟩
end IndexTheory.Index.CoulombMaxPeetre
#lint- only unusedArguments simpNF synTaut
