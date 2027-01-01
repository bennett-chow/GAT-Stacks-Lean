/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! Injective compact perturbations of bounded isomorphisms are bijective. -/

namespace IsCompactOperator

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- The Fredholm alternative in the form used for elliptic inverses. -/
theorem bijective_id_sub_of_injective {T : X →L[𝕜] X} (hT : IsCompactOperator T)
    (hinj : Function.Injective (1 - T : X →L[𝕜] X)) :
    Function.Bijective (1 - T : X →L[𝕜] X) := by
  rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : 𝕜) ≠ 0) with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have heq : T x = x := by
      simpa using (Module.End.mem_eigenspace_iff.mp hx.1)
    have hz : (1 - T : X →L[𝕜] X) x = (1 - T : X →L[𝕜] X) 0 := by
      simp [heq]
    exact (hx.2 (hinj hz)).elim
  · rw [spectrum.mem_resolventSet_iff] at h
    exact ContinuousLinearMap.isUnit_iff_bijective.mp (by simpa using h)

end IsCompactOperator

namespace ContinuousLinearEquiv

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An injective compact perturbation of a bounded isomorphism is bijective.
No surjectivity or inverse of the perturbed map is assumed. -/
theorem bijective_add_of_isCompactOperator (e : X ≃L[𝕜] Y) (K : X →L[𝕜] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective (e.toContinuousLinearMap + K)) :
    Function.Bijective (e.toContinuousLinearMap + K) := by
  let T : X →L[𝕜] X := -(e.symm.toContinuousLinearMap.comp K)
  have hT : IsCompactOperator T := (hK.clm_comp e.symm.toContinuousLinearMap).neg
  have hformula (x : X) : (1 - T : X →L[𝕜] X) x =
      e.symm ((e.toContinuousLinearMap + K) x) := by
    simp [T, map_add]
  have hBi : Function.Injective (1 - T : X →L[𝕜] X) := by
    intro x y hxy
    apply hinj
    apply e.symm.injective
    simpa only [← hformula] using hxy
  refine ⟨hinj, fun y => ?_⟩
  obtain ⟨x, hx⟩ := (hT.bijective_id_sub_of_injective hBi).2 (e.symm y)
  refine ⟨x, e.symm.injective ?_⟩
  simpa only [hformula] using hx

end ContinuousLinearEquiv
