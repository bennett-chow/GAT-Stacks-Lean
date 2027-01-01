import IndexTheory.SpinCIndex.IntegratedRemainder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantitative assembly of the four-dimensional local heat argument

This module consumes a genuine original-fiber expansion and its uniform
operator-norm remainder. It derives the integrated coefficient limit and then
compares it with an independently supplied constant analytic heat trace.
It does not define the second coefficient by the desired characteristic
polynomial and does not export either geometric index headline.
-/

noncomputable section

open ContinuousLinearMap MeasureTheory Filter Set
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {X : Type*} [MeasurableSpace X] {Ep Em : X → Type*}
  [∀ x, NormedAddCommGroup (Ep x)] [∀ x, InnerProductSpace ℂ (Ep x)]
  [∀ x, FiniteDimensional ℂ (Ep x)]
  [∀ x, NormedAddCommGroup (Em x)] [∀ x, InnerProductSpace ℂ (Em x)]
  [∀ x, FiniteDimensional ℂ (Em x)]

omit [MeasurableSpace X] in
/-- The actual complex fiber supertrace is additive in the two chiral maps. -/
theorem fiberSupertrace_add
    (Ap Bp : ∀ x, Ep x →L[ℂ] Ep x) (Am Bm : ∀ x, Em x →L[ℂ] Em x) (x : X) :
    fiberSupertrace (Ap + Bp) (Am + Bm) x =
      fiberSupertrace Ap Am x + fiberSupertrace Bp Bm x := by
  simp only [fiberSupertrace, Pi.add_apply, map_add, Complex.add_re]
  ring

omit [MeasurableSpace X] in
/-- Real scalar multiplication preserves the complex trace normalization. -/
theorem fiberSupertrace_real_smul
    (Ap : ∀ x, Ep x →L[ℂ] Ep x) (Am : ∀ x, Em x →L[ℂ] Em x) (a : ℝ) (x : X) :
    fiberSupertrace (a • Ap) (a • Am) x = a * fiberSupertrace Ap Am x := by
  simp only [fiberSupertrace, Pi.smul_apply]
  rw [map_real_smul finiteComplexTrace finiteComplexTrace.continuous,
    map_real_smul finiteComplexTrace finiteComplexTrace.continuous]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

omit [MeasurableSpace X] in
/-- In four dimensions, cancellation of the first two graded coefficients
leaves exactly (4 pi)^(-2) times the actual second coefficient plus remainder. -/
theorem fiberSupertrace_expansion4
    (Up : ℕ → ∀ x, Ep x →L[ℂ] Ep x) (Um : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (Rp : ∀ x, Ep x →L[ℂ] Ep x) (Rm : ∀ x, Em x →L[ℂ] Em x)
    (hzero : ∀ x, fiberSupertrace (Up 0) (Um 0) x = 0)
    (hone : ∀ x, fiberSupertrace (Up 1) (Um 1) x = 0)
    {t : ℝ} (ht : 0 < t) (x : X) :
    fiberSupertrace
      (((4 * Real.pi * t) ^ 2)⁻¹ • (Up 0 + t • Up 1 + t ^ 2 • Up 2) + Rp)
      (((4 * Real.pi * t) ^ 2)⁻¹ • (Um 0 + t • Um 1 + t ^ 2 • Um 2) + Rm) x =
      ((4 * Real.pi) ^ 2)⁻¹ * fiberSupertrace (Up 2) (Um 2) x +
        fiberSupertrace Rp Rm x := by
  rw [fiberSupertrace_add, fiberSupertrace_real_smul,
    fiberSupertrace_add, fiberSupertrace_add, fiberSupertrace_real_smul,
    fiberSupertrace_real_smul, hzero, hone]
  have ht0 : t ≠ 0 := ht.ne'
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The actual fiber expansion and uniform O(t) remainder determine the
integrated second coefficient. The analytic heat trace may subsequently be
identified with the genuine Fredholm index by the checked original-Pro bridge. -/
theorem constant_heat_trace_eq_integrated_coefficient4
    (μ : Measure X) [IsFiniteMeasure μ]
    (Kp : ℝ → ∀ x, Ep x →L[ℂ] Ep x) (Km : ℝ → ∀ x, Em x →L[ℂ] Em x)
    (Up : ℕ → ∀ x, Ep x →L[ℂ] Ep x) (Um : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (Rp : ℝ → ∀ x, Ep x →L[ℂ] Ep x) (Rm : ℝ → ∀ x, Em x →L[ℂ] Em x)
    (np nm : ℕ) (hp : ∀ x, Module.finrank ℂ (Ep x) = np)
    (hm : ∀ x, Module.finrank ℂ (Em x) = nm)
    (C : ℝ)
    (hRp : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖Rp t x‖ ≤ C * t)
    (hRm : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖Rm t x‖ ≤ C * t)
    (hRmeas : ∀ t : ℝ, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (fiberSupertrace (Rp t) (Rm t)) μ)
    (hU : Integrable (fiberSupertrace (Up 2) (Um 2)) μ)
    (hzero : ∀ x, fiberSupertrace (Up 0) (Um 0) x = 0)
    (hone : ∀ x, fiberSupertrace (Up 1) (Um 1) x = 0)
    (hexp : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Kp t = ((4 * Real.pi * t) ^ 2)⁻¹ • (Up 0 + t • Up 1 + t ^ 2 • Up 2) + Rp t)
    (hexm : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Km t = ((4 * Real.pi * t) ^ 2)⁻¹ • (Um 0 + t • Um 1 + t ^ 2 • Um 2) + Rm t)
    (k : ℝ) (htrace : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ x, fiberSupertrace (Kp t) (Km t) x ∂μ = k) :
    k = ((4 * Real.pi) ^ 2)⁻¹ * ∫ x, fiberSupertrace (Up 2) (Um 2) x ∂μ := by
  let a : ℝ := ((4 * Real.pi) ^ 2)⁻¹ * ∫ x, fiberSupertrace (Up 2) (Um 2) x ∂μ
  have hR := tendsto_integral_fiberSupertrace_of_uniform_linear_bound μ Rp Rm np nm
    hp hm C hRp hRm hRmeas
  have hlim : Tendsto (fun t : ℝ => a + ∫ x, fiberSupertrace (Rp t) (Rm t) x ∂μ)
      (𝓝[>] 0) (𝓝 a) := by simpa using hR.const_add a
  have he : (fun t : ℝ => a + ∫ x, fiberSupertrace (Rp t) (Rm t) x ∂μ) =ᶠ[𝓝[>] 0]
      (fun _ => k) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [← htrace t ht.1 ht.2.le, hexp t ht.1 ht.2.le, hexm t ht.1 ht.2.le]
    simp_rw [fiberSupertrace_expansion4 Up Um (Rp t) (Rm t) hzero hone ht.1]
    rw [integral_add (hU.const_mul _) (integrable_fiberSupertrace_and_integral_bound μ
      (Rp t) (Rm t) np nm hp hm (hRp t ht.1 ht.2.le) (hRm t ht.1 ht.2.le)
      (hRmeas t ht.1 ht.2.le)).1, integral_const_mul]
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he)

end IndexTheory.SpinCIndex
