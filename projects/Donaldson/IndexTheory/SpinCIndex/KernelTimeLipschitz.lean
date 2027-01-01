import IndexTheory.SpinCIndex.HeatTimeLipschitz
import IndexTheory.SpinCIndex.SectionKernel

/-!
# Uniform time estimates for the original two-fiber spectral kernel

The same constant controls both bundle points in their original Hermitian norms.
This permits a moving-time initial-column argument with a uniform L1 bound,
without pretending that an approximate delta column converges in L2.
-/

noncomputable section

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, CompleteSpace (E x)]

/-- One polynomial heat moment bounds the time difference of the actual kernel
in operator norm, simultaneously at every pair of original fibers. -/
theorem norm_spectralSectionKernel_sub_le
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {δ s t : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (ht : δ ≤ t)
    (hsum : Summable (fun j => Real.exp (-(δ / 2) * rate j))) (x y : X) :
    ‖spectralSectionKernel ψ rate s x y - spectralSectionKernel ψ rate t x y‖ ≤
      (∑' j, C ^ 2 * ((rate j + 1) ^ (m + m + 1) * Real.exp (-δ * rate j))) *
        ‖s - t‖ :=
  norm_sub_heatSeries_le rate hrate
    (fun j => InnerProductSpace.rankOne ℂ (ψ j x) (ψ j y)) (C ^ 2) (sq_nonneg C)
    (m + m) (fun j => norm_rankOne_section_le ψ rate hrate C hC m hψ j x y)
    hδ hs ht hsum

/-- Applying the same original-fiber time estimate retains the input norm at
its own point; no global trivialization or L2 point evaluation is introduced. -/
theorem norm_spectralSectionKernel_sub_apply_le
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {δ s t : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (ht : δ ≤ t)
    (hsum : Summable (fun j => Real.exp (-(δ / 2) * rate j)))
    (x y : X) (v : E y) :
    ‖spectralSectionKernel ψ rate s x y v - spectralSectionKernel ψ rate t x y v‖ ≤
      ((∑' j, C ^ 2 * ((rate j + 1) ^ (m + m + 1) * Real.exp (-δ * rate j))) *
        ‖s - t‖) * ‖v‖ := by
  calc
    _ = ‖(spectralSectionKernel ψ rate s x y - spectralSectionKernel ψ rate t x y) v‖ := rfl
    _ ≤ ‖spectralSectionKernel ψ rate s x y - spectralSectionKernel ψ rate t x y‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (norm_spectralSectionKernel_sub_le ψ rate hrate C hC m hψ hδ hs ht hsum x y)
      (norm_nonneg v)

end IndexTheory.SpinCIndex
