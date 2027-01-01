import IndexTheory.SpinCIndex.KernelAction
import IndexTheory.SpinCIndex.SectionL2Comparison
import IndexTheory.SpinCIndex.SmoothKernelTrace

/-!
# The original energy kernel acts as the original heat operator

The original integrated inner-product law identifies the kernel coefficients.
The actual pointwise kernel action, once represented by an original smooth
section, has the original Hilbert heat image. Existence of that representative
requires geometric regularity and is left visible.
-/

noncomputable section

open ContinuousLinearMap MeasureTheory

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {X E E' V H F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {B : X → Type*}
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℂ (B x)]
  [∀ x, FiniteDimensional ℂ (B x)]
  {i : V →L[ℂ] H} {D : V →L[ℂ] F} {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}

/-- The original measure and original Hermitian pairing identify every kernel
coefficient with the Fourier coefficient of the original L² inclusion. -/
theorem energySectionKernel_apply_integral
    (C : SmoothEnergyCore i D f g) (ev : E → ∀ x, B x) (μ : Measure X)
    (hi : ∀ s u, Integrable (fun x => inner ℂ (ev s x) (ev u x)) μ)
    (hn : ∀ s u, ∫ x, inner ℂ (ev s x) (ev u x) ∂μ = inner ℂ s u)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (m : ℕ)
    (hb : ∀ j x, ‖ev (C.smoothEigenvector h hc hd hreg j) x‖ ≤
      C₀ * (energyEigenrate i D h j + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-(t / 2) * energyEigenrate i D h j)))
    (u : E) (hu : Integrable (fun x => ‖ev u x‖) μ) (x : X) :
    Integrable (fun y => C.energySectionKernel ev h hc hd hreg t x y (ev u y)) μ ∧
      (∫ y, C.energySectionKernel ev h hc hd hreg t x y (ev u y) ∂μ) =
        ∑' j, Real.exp (-t * energyEigenrate i D h j) •
          ((energyEigenbasis i D h hc hd).repr (C.sourceEmbedding u) j •
            ev (C.smoothEigenvector h hc hd hreg j) x) := by
  let : ∀ x, CompleteSpace (B x) := fun x => FiniteDimensional.complete ℂ (B x)
  have hh := integrable_and_integral_spectralSectionKernel_apply μ
    (fun j => ev (C.smoothEigenvector h hc hd hreg j)) (energyEigenrate i D h)
    (energyEigenrate_nonneg i D h hd) C₀ hC₀ m hb ht hs (ev u) hu
    (fun j => hi (C.smoothEigenvector h hc hd hreg j) u) x
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply tsum_congr
  intro j
  rw [hn, (energyEigenbasis i D h hc hd).repr_apply_apply,
    ← C.smoothEigenvector_embedding h hc hd hreg j, C.sourceEmbedding.inner_map_map]

/-- If the original kernel integral is represented by an original smooth
section, its ORIGINAL L² embedding equals the SAME original energy heat.
Regularity must construct this representative; no Hilbert-operator equality
or heat-index formula is supplied as a premise. -/
theorem energySectionKernel_represents_heat
    (C : SmoothEnergyCore i D f g) (ev : E →ₗ[ℂ] ∀ x, B x)
    (μ : Measure X) [IsFiniteMeasure μ]
    (hi : ∀ s u, Integrable (fun x => inner ℂ (ev s x) (ev u x)) μ)
    (hn : ∀ s u, ∫ x, inner ℂ (ev s x) (ev u x) ∂μ = inner ℂ s u)
    (hnorm : ∀ s, ‖s‖ ^ 2 = ∫ x, ‖ev s x‖ ^ 2 ∂μ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (m : ℕ)
    (hb : ∀ j x, ‖ev (C.smoothEigenvector h hc hd hreg j) x‖ ≤
      C₀ * (energyEigenrate i D h j + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-(t / 2) * energyEigenrate i D h j)))
    (u : E) (hu : Integrable (fun x => ‖ev u x‖) μ) (v : E)
    (hv : ∀ x, ev v x = ∫ y, C.energySectionKernel ev h hc hd hreg t x y (ev u y) ∂μ) :
    C.sourceEmbedding v = energyHeat i D h hc hd t.toNNReal (C.sourceEmbedding u) := by
  let : ∀ x, CompleteSpace (B x) := fun x => FiniteDimensional.complete ℂ (B x)
  apply embedding_eq_spectralHeat_of_section_series μ ev hnorm C.sourceEmbedding
    (energyEigenbasis i D h hc hd) (fun j => (C.smoothEigenvector h hc hd hreg j : E))
    (C.smoothEigenvector_embedding h hc hd hreg) (energyEigenrate i D h)
    (energyEigenrate_nonneg i D h hd) C₀ m hb ht hs (C.sourceEmbedding u) v
  intro x
  exact (hv x).trans (C.energySectionKernel_apply_integral ev μ hi hn h hc hd hreg
    C₀ hC₀ m hb ht hs u hu x).2

end IndexTheory.SpinCIndex.SmoothEnergyCore
