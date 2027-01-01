import Mathlib.Analysis.Normed.Operator.Extend

/-! # Completion of a genuinely intertwined native smooth operator -/
noncomputable section
open Set
namespace Smoothability.SpinSpinCCompatibility

variable {𝕜 E F X Y Z W : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (t : E ≃ₗ[𝕜] F) (e : E →ₗ[𝕜] X) (f : F →ₗ[𝕜] Z)
  (U : X ≃L[𝕜] Z) (V : Y ≃L[𝕜] W) (D : X →L[𝕜] Y) (d : F →ₗ[𝕜] W)
  (hU : ∀ x, U (e x) = f (t x)) (hd : ∀ x, d (t x) = V (D (e x)))

include hU hd

/-- The comparison is used to prove a bound; the dense operator `d` retains its own definition. -/
theorem native_smooth_eq_comparison (x : F) :
    d x = (V.toContinuousLinearMap.comp (D.comp U.symm.toContinuousLinearMap)) (f x) := by
  have hu : U.symm (f x) = e (t.symm x) := by
    have he := congrArg U.symm (hU (t.symm x))
    simpa only [U.symm_apply_apply, t.apply_symm_apply] using he.symm
  have h := hd (t.symm x)
  rw [t.apply_symm_apply] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hu] using h

/-- A uniform bound is derived from proved smooth compatibility and actual completion maps. -/
theorem exists_native_smooth_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖d x‖ ≤ B * ‖f x‖ := by
  let T := V.toContinuousLinearMap.comp (D.comp U.symm.toContinuousLinearMap)
  refine ⟨‖T‖, T.opNorm_nonneg, fun x => ?_⟩
  rw [native_smooth_eq_comparison t e f U V D d hU hd]
  exact T.le_opNorm _

variable [CompleteSpace W]

/-- The extension of the actual native smooth map equals the comparison by uniqueness. -/
theorem native_extension_eq_comparison (hf : DenseRange f) :
    d.extendOfNorm f = V.toContinuousLinearMap.comp (D.comp U.symm.toContinuousLinearMap) := by
  let T := V.toContinuousLinearMap.comp (D.comp U.symm.toContinuousLinearMap)
  have hnorm (x : F) : ‖d x‖ ≤ ‖T‖ * ‖f x‖ := by
    rw [native_smooth_eq_comparison t e f U V D d hU hd]
    exact T.le_opNorm _
  apply LinearMap.extendOfNorm_unique hf ‖T‖ hnorm
  ext x
  exact (native_smooth_eq_comparison t e f U V D d hU hd x).symm

/-- The whole completed native operator intertwines with the original actual operator. -/
theorem native_extension_intertwines (hf : DenseRange f) (x : X) :
    d.extendOfNorm f (U x) = V (D x) := by
  rw [native_extension_eq_comparison t e f U V D d hU hd hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The native extension preserves its original smooth restriction. -/
theorem native_extension_smooth (hf : DenseRange f) (x : F) :
    d.extendOfNorm f (f x) = d x := by
  obtain ⟨B, _, hB⟩ := exists_native_smooth_bound t e f U V D d hU hd
  exact LinearMap.extendOfNorm_eq hf ⟨B, hB⟩ x

omit hd [CompleteSpace W] in
/-- Two actual continuous maps agreeing on a dense smooth carrier agree after completion. -/
theorem completed_maps_intertwine
    (he : DenseRange e) (j : X →L[𝕜] Y) (k : Z →L[𝕜] W)
    (hjk : ∀ x, k (f (t x)) = V (j (e x))) (x : X) :
    k (U x) = V (j x) := by
  refine he.induction ?_
    (isClosed_eq (k.continuous.comp U.continuous) (V.continuous.comp j.continuous)) x
  rintro _ ⟨y, rfl⟩
  rw [hU]
  exact hjk y

end Smoothability.SpinSpinCCompatibility
