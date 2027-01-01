import IndexTheory.SpinCIndex.SpectralReindex
import IndexTheory.SpinCIndex.HeatTrace

/-!
# The actual energy heat trace in original smooth spectral coordinates

This is the operator/spectrum comparison needed before chiral cancellation.
The complex heat operator and arbitrary test Hilbert basis are retained.
-/

noncomputable section

open ContinuousLinearMap Module.End
open scoped NNReal

namespace IndexTheory.SpinCIndex.SmoothEnergyCore

variable {κ E E' V H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {i : V →L[ℂ] H} {D : V →L[ℂ] F} {f : E →ₗ[ℂ] E'} {g : E' →ₗ[ℂ] E}

/-- The analytic diagonal trace of the original bounded heat family equals
the sum over original smooth squared rates with their complex multiplicities. -/
theorem energyHeat_hasSum_smooth_multiplicities (C : SmoothEnergyCore i D f g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (hreg : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace i D r,
      ∃ x, C.lift x = (u : V)) (e : HilbertBasis κ ℂ H) (t : ℝ≥0)
    (hs : Summable (fun j : EnergyEigenmode i D h => Real.exp (-energyEigenrate i D h j * t))) :
    HasSum (fun j => inner ℂ (e j) (energyHeat i D h hc hd t (e j)))
      ((∑' r : ℝ, Real.exp (-r * t) *
        (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ) : ℝ) : ℂ) := by
  have he : (∑' r : ℝ, Real.exp (-r * t) *
      (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ)) =
      ∑' j : EnergyEigenmode i D h, Real.exp (-energyEigenrate i D h j * t) :=
    (C.hasSum_weighted_smooth_multiplicities h hd hreg
      (fun r => Real.exp (-r * t)) hs).tsum_eq
  rw [he]
  exact energyHeat_hasSum_diagonal i D h hc hd e t hs

end IndexTheory.SpinCIndex.SmoothEnergyCore
