import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module

/-! First derivatives of a linear-map-valued one-form in radial gauge. -/
noncomputable section
open Filter
open scoped Topology
namespace HasFDerivAt
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : E → E →L[ℝ] V} {A' : E →L[ℝ] E →L[ℝ] V}

/-- A differentiable one-form in radial gauge vanishes at its center. -/
theorem oneForm_zero_of_radial (hA : HasFDerivAt A A' 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), A x x = 0) : A 0 = 0 := by
  have h := hA.clm_apply (hasFDerivAt_id (0 : E))
  have heq : (fun x => A x x) =ᶠ[𝓝 (0 : E)] fun _ => (0 : V) := hrad
  have hz := (hasFDerivAt_const (𝕜 := ℝ) (0 : V) (0 : E)).congr_of_eventuallyEq heq
  have hd := h.unique hz
  simpa using hd

private theorem oneForm_derivative_diagonal (hA : HasFDerivAt A A' 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), A x x = 0) (v : E) : A' v v = 0 := by
  have hzero := hA.oneForm_zero_of_radial hrad
  have heq : (fun t : ℝ => A (t • v) v) =ᶠ[𝓝 0] fun _ => (0 : V) := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (show Continuous (fun t : ℝ => t • v) from
        continuous_id.smul continuous_const).tendsto (0 : ℝ)
    filter_upwards [ht.eventually hrad] with t ht
    by_cases h : t = 0
    · simp [h, hzero]
    · rw [map_smul] at ht
      exact (smul_eq_zero.mp ht).resolve_left h
  have hline : HasDerivAt (fun t : ℝ => A (t • v)) (A' v) 0 := by
    simpa using! hA.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
  have hd := hline.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hz := (hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq heq
  simpa using hd.unique hz

/-- The first derivative of a differentiable radial one-form is alternating. -/
theorem oneForm_derivative_antisymm_of_radial (hA : HasFDerivAt A A' 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : E), A x x = 0) (u v : E) : A' u v = -A' v u := by
  have hu := hA.oneForm_derivative_diagonal hrad u
  have hv := hA.oneForm_derivative_diagonal hrad v
  have huv := hA.oneForm_derivative_diagonal hrad (u + v)
  simp only [map_add, add_apply, hu, hv, zero_add, add_zero] at huv
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using huv)

end HasFDerivAt
