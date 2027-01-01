/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.RegularSubstitution

/-! # Exact regular-value energy of the prescribed radial inverse -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace RicciFlow.Analysis.Rearrangement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Actual Euclidean gradient energy of the fixed radial inverse, restricted
to regular values. Null exceptional values include both cap endpoints and may
have positive-volume spatial preimages. -/
theorem integral_radial_cappedInverse_energy (μ : Measure E) [μ.IsAddHaarMeasure]
    {r r' : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ r a - r b)
    {N : Set ℝ} (hN : IsClosed N) (hN0 : volume N = 0)
    (hzero : 0 ∈ N) (hcap : M ∈ N)
    (hder : ∀ s ∈ Ioo 0 M \ N, HasDerivAt r (r' s) s)
    (hne : ∀ s ∈ Ioo 0 M \ N, r' s ≠ 0)
    (hpos : ∀ s ∈ Ioo 0 M, 0 < r s) :
    (∫ x, ‖gradient (fun y : E => cappedAntitoneInverse r M ‖y‖) x‖ ^ 2 ∂μ) =
      (Module.finrank ℝ E : ℝ) * μ.real (ball 0 1) *
        ∫ s in Ioo 0 M \ N, r s ^ (Module.finrank ℝ E - 1) / (-r' s) := by
  have hφ := cappedAntitoneInverse_lipschitz_of_Ioo hM hc hr hgap
  rw [Euclidean.integral_gradient_comp_norm_sq_eq_integral_good_radii μ hφ
    (cappedAntitoneInverse_antitone r hM) hN.measurableSet hN0]
  have him := image_radius_compl_exceptional hM
    (strictAntiOn_of_decrease_Ioo hc hr hgap) hzero hcap
    (fun s hs => (hder s hs).continuousAt) hpos
  rw [← him]
  congr 1
  exact integral_inverse_energy_image hM hc hr hgap (isOpen_Ioo.sdiff hN)
    sdiff_subset hder hne (fun ρ => ρ ^ (Module.finrank ℝ E - 1))

omit [Nontrivial E] in
/-- The actual radial inverse has finite Dirichlet energy. Its vanishing outside
the initial radius is derived from the same capped-inverse construction. -/
theorem integrable_gradient_radial_cappedInverse (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ r a - r b) :
    Integrable (fun x : E => ‖gradient (fun y : E =>
      cappedAntitoneInverse r M ‖y‖) x‖ ^ 2) μ :=
  Euclidean.integrable_gradient_comp_norm_sq μ
    (cappedAntitoneInverse_lipschitz_of_Ioo hM hc hr hgap)
    (fun _ hρ => cappedAntitoneInverse_eq_zero_of_ge hM hr hρ)

/-- The regular-value reciprocal-derivative energy integral is finite as well.
Its finiteness follows from the actual radial function, not an extra assumption. -/
theorem integrableOn_radius_energy (μ : Measure E) [μ.IsAddHaarMeasure]
    {r r' : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ r a - r b)
    {G : Set ℝ} (hG : IsOpen G) (hGI : G ⊆ Ioo 0 M)
    (hder : ∀ s ∈ G, HasDerivAt r (r' s) s)
    (hne : ∀ s ∈ G, r' s ≠ 0) (hpos : ∀ s ∈ G, 0 < r s) :
    IntegrableOn (fun s => r s ^ (Module.finrank ℝ E - 1) / (-r' s)) G := by
  apply (integrableOn_inverse_energy_image_iff hM hc hr hgap hG hGI hder hne
    (fun ρ => ρ ^ (Module.finrank ℝ E - 1))).mp
  have hi := Euclidean.integrableOn_deriv_sq_radial_weight μ
    (cappedAntitoneInverse_lipschitz_of_Ioo hM hc hr hgap)
    (fun _ hρ => cappedAntitoneInverse_eq_zero_of_ge hM hr hρ)
  apply hi.mono_set
  rintro ρ ⟨s, hs, rfl⟩
  exact hpos s hs

end RicciFlow.Analysis.Rearrangement
