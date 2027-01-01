import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Faithful and compact native inclusions under actual completion equivalences -/
noncomputable section
namespace Smoothability.SpinSpinCCompatibility
variable {𝕜 X Y Z W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (U : X ≃L[𝕜] Z) (V : Y ≃L[𝕜] W) (j : X →L[𝕜] Y) (k : Z →L[𝕜] W)
  (h : ∀ x, k (U x) = V (j x))

include h in
/-- A commutative square identifies the existing inclusion, without redefining it. -/
theorem inclusion_eq_comparison :
    k = V.toContinuousLinearMap.comp (j.comp U.symm.toContinuousLinearMap) := by
  ext x
  have he := h (U.symm x)
  simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using he

include h in
/-- Faithfulness follows from the actual original inclusion and the proved square. -/
theorem inclusion_injective_of_intertwining (hj : Function.Injective j) : Function.Injective k := by
  intro x y hxy
  have hx := h (U.symm x)
  have hy := h (U.symm y)
  rw [U.apply_symm_apply] at hx hy
  exact U.symm.injective (hj (V.injective (hx.symm.trans (hxy.trans hy))))

include h in
/-- Compactness follows from the original compact inclusion and the actual comparison maps. -/
theorem inclusion_compact_of_intertwining (hj : IsCompactOperator j) : IsCompactOperator k := by
  rw [inclusion_eq_comparison U V j k h]
  exact (hj.comp_clm U.symm.toContinuousLinearMap).clm_comp V.toContinuousLinearMap

end Smoothability.SpinSpinCCompatibility
