import IndexTheory.SpinCIndex.FiberTraceBound
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From uniform original-fiber remainders to an integrated supertrace limit

The scalar function is the real part of the actual complex chiral trace.
Measurability is explicit, integrability is proved from the uniform bound and
the same finite measure, and the integral tends to zero by a quantitative
estimate. No pointwise-only limit is exchanged with integration.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {X : Type*} [MeasurableSpace X] {Ep Em : X → Type*}
  [∀ x, NormedAddCommGroup (Ep x)] [∀ x, InnerProductSpace ℂ (Ep x)]
  [∀ x, FiniteDimensional ℂ (Ep x)]
  [∀ x, NormedAddCommGroup (Em x)] [∀ x, InnerProductSpace ℂ (Em x)]
  [∀ x, FiniteDimensional ℂ (Em x)]

/-- Real part of the complex supertrace on the original two chiral fibers. -/
def fiberSupertrace (Tp : ∀ x, Ep x →L[ℂ] Ep x) (Tm : ∀ x, Em x →L[ℂ] Em x)
    (x : X) : ℝ :=
  (ContinuousLinearMap.finiteComplexTrace (Tp x)).re -
    (ContinuousLinearMap.finiteComplexTrace (Tm x)).re

/-- A common operator-norm remainder bound controls the integral using the
sum of the two COMPLEX ranks and the volume of the same measure. -/
theorem integrable_fiberSupertrace_and_integral_bound
    (μ : Measure X) [IsFiniteMeasure μ]
    (Tp : ∀ x, Ep x →L[ℂ] Ep x) (Tm : ∀ x, Em x →L[ℂ] Em x)
    (np nm : ℕ) (hp : ∀ x, Module.finrank ℂ (Ep x) = np)
    (hm : ∀ x, Module.finrank ℂ (Em x) = nm)
    {B : ℝ} (hTp : ∀ x, ‖Tp x‖ ≤ B) (hTm : ∀ x, ‖Tm x‖ ≤ B)
    (hmeas : AEStronglyMeasurable (fiberSupertrace Tp Tm) μ) :
    Integrable (fiberSupertrace Tp Tm) μ ∧
      |∫ x, fiberSupertrace Tp Tm x ∂μ| ≤ (np + nm : ℕ) * B * μ.real univ := by
  have hb (x : X) : ‖fiberSupertrace Tp Tm x‖ ≤ (np + nm : ℕ) * B := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (Module.finrank ℂ (Ep x) : ℝ) * ‖Tp x‖ +
          (Module.finrank ℂ (Em x) : ℝ) * ‖Tm x‖ := abs_re_chiralTrace_sub_le _ _
      _ ≤ (np : ℝ) * B + (nm : ℝ) * B := by
        rw [hp, hm]
        exact add_le_add (mul_le_mul_of_nonneg_left (hTp x) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (hTm x) (Nat.cast_nonneg _))
      _ = _ := by push_cast; ring
  have hae := ae_of_all μ hb
  refine ⟨Integrable.of_bound hmeas _ hae, ?_⟩
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae

/-- A uniform O(t) bound in the original chiral fibers yields a vanishing
integrated supertrace error as positive time tends to zero. -/
theorem tendsto_integral_fiberSupertrace_of_uniform_linear_bound
    (μ : Measure X) [IsFiniteMeasure μ]
    (Tp : ℝ → ∀ x, Ep x →L[ℂ] Ep x) (Tm : ℝ → ∀ x, Em x →L[ℂ] Em x)
    (np nm : ℕ) (hp : ∀ x, Module.finrank ℂ (Ep x) = np)
    (hm : ∀ x, Module.finrank ℂ (Em x) = nm)
    (C : ℝ)
    (hTp : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖Tp t x‖ ≤ C * t)
    (hTm : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖Tm t x‖ ≤ C * t)
    (hmeas : ∀ t : ℝ, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (fiberSupertrace (Tp t) (Tm t)) μ) :
    Tendsto (fun t : ℝ => ∫ x, fiberSupertrace (Tp t) (Tm t) x ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => (np + nm : ℕ) * (C * t) * μ.real univ)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hb := (integrable_fiberSupertrace_and_integral_bound μ (Tp t) (Tm t)
      np nm hp hm (hTp t ht.1 ht.2.le) (hTm t ht.1 ht.2.le)
      (hmeas t ht.1 ht.2.le)).2
    simpa only [Real.norm_eq_abs] using hb
  · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hid.const_mul C).const_mul ((np + nm : ℕ) : ℝ)).mul_const (μ.real univ)

end IndexTheory.SpinCIndex
