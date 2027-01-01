import IndexTheory.SpinCIndex.SmoothEigenbasis
import IndexTheory.SpinCIndex.KernelTraceIntegrability
import IndexTheory.SpinCIndex.HeatTrace

/-!
# Fiber kernels of the same original energy eigenbasis

The coefficient sections are the previously constructed original smooth
representatives, evaluated in the original fibers. Their L² normalization is
derived from the core embedding and the supplied same-measure norm identity.
The integral of this kernel's trace equals the same energy heat diagonal trace.
The geometric heat equation and kernel-operator equality are not assumed.
-/

noncomputable section

open ContinuousLinearMap MeasureTheory

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {κ X E E' V H F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {B : X → Type*}
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℂ (B x)]
  [∀ x, FiniteDimensional ℂ (B x)]
  {i : V →L[ℂ] H} {D : V →L[ℂ] F} {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}

/-- The actual section kernel formed from the original smooth representatives
of the SAME compact-energy Hilbert basis. `ev` is original section evaluation. -/
def energySectionKernel (C : SmoothEnergyCore i D f g) (ev : E → ∀ x, B x)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (t : ℝ) (x y : X) : B y →L[ℂ] B x :=
  spectralSectionKernel (fun j => ev (C.smoothEigenvector h hc hd hreg j))
    (energyEigenrate i D h) t x y

/-- The original L² norm law gives the integrated trace of the same original
energy-basis kernel. No independent normalization for a replacement basis. -/
theorem integral_re_trace_energySectionKernel
    (C : SmoothEnergyCore i D f g) (ev : E → ∀ x, B x) (μ : Measure X)
    (hi : ∀ s, Integrable (fun x => ‖ev s x‖ ^ 2) μ)
    (hn : ∀ s, ∫ x, ‖ev s x‖ ^ 2 ∂μ = ‖s‖ ^ 2)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (m : ℕ)
    (hb : ∀ j x, ‖ev (C.smoothEigenvector h hc hd hreg j) x‖ ≤
      C₀ * (energyEigenrate i D h j + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-(t / 2) * energyEigenrate i D h j))) :
    (∫ x, (finiteComplexTrace (C.energySectionKernel ev h hc hd hreg t x x)).re ∂μ) =
      ∑' j : EnergyEigenmode i D h, Real.exp (-t * energyEigenrate i D h j) := by
  apply integral_re_trace_spectralSectionKernel μ _ _
    (energyEigenrate_nonneg i D h hd) C₀ hC₀ m hb
    (fun j => hi (C.smoothEigenvector h hc hd hreg j)) _ ht hs
  intro j
  rw [hn, C.smoothEigenvector_norm, one_pow]

/-- Integrability of that same trace is derived separately before using
linearity of the integral to subtract the two chiralities. -/
theorem integrable_re_trace_energySectionKernel
    (C : SmoothEnergyCore i D f g) (ev : E → ∀ x, B x)
    (μ : Measure X) [IsFiniteMeasure μ]
    (hi : ∀ s, Integrable (fun x => ‖ev s x‖ ^ 2) μ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (m : ℕ)
    (hb : ∀ j x, ‖ev (C.smoothEigenvector h hc hd hreg j) x‖ ≤
      C₀ * (energyEigenrate i D h j + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-(t / 2) * energyEigenrate i D h j))) :
    Integrable (fun x =>
      (finiteComplexTrace (C.energySectionKernel ev h hc hd hreg t x x)).re) μ :=
  integrable_re_trace_spectralSectionKernel μ _ _ (energyEigenrate_nonneg i D h hd)
    C₀ hC₀ m hb (fun j => hi (C.smoothEigenvector h hc hd hreg j)) ht hs

/-- The integral of the original-basis kernel trace is exactly the real part
of the SAME analytic energy-heat trace in ANY complex Hilbert basis. -/
theorem energySectionKernel_integral_eq_heat_diagonal
    (C : SmoothEnergyCore i D f g) (ev : E → ∀ x, B x) (μ : Measure X)
    (hi : ∀ s, Integrable (fun x => ‖ev s x‖ ^ 2) μ)
    (hn : ∀ s, ∫ x, ‖ev s x‖ ^ 2 ∂μ = ‖s‖ ^ 2)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (m : ℕ)
    (hb : ∀ j x, ‖ev (C.smoothEigenvector h hc hd hreg j) x‖ ≤
      C₀ * (energyEigenrate i D h j + 1) ^ m)
    (e : HilbertBasis κ ℂ H) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-(t / 2) * energyEigenrate i D h j))) :
    (∫ x, (finiteComplexTrace (C.energySectionKernel ev h hc hd hreg t x x)).re ∂μ) =
      (∑' j, inner ℂ (e j) (energyHeat i D h hc hd t.toNNReal (e j))).re := by
  have hs' : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-energyEigenrate i D h j * (t.toNNReal : ℝ))) := by
    have hh := Real.summable_one_add_pow_heat_of_halfTime (energyEigenrate i D h)
      (energyEigenrate_nonneg i D h hd) ht hs 0
    apply hh.congr
    intro j
    simp only [pow_zero, one_mul, Real.coe_toNNReal t ht.le]
    congr 1
    ring
  rw [(energyHeat_hasSum_diagonal i D h hc hd e t.toNNReal hs').tsum_eq,
    Complex.ofReal_re, C.integral_re_trace_energySectionKernel ev μ hi hn h hc hd hreg
      C₀ hC₀ m hb ht hs]
  apply tsum_congr
  intro j
  rw [Real.coe_toNNReal t ht.le]
  congr 1
  ring

end IndexTheory.SpinCIndex.SmoothEnergyCore
