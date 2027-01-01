/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Stationary for area if and only if the mean curvature vanishes

Let `U` be an open set of parameters in a finite-dimensional real vector space `E`, and let
`μ` be the area measure of an immersed patch, pulled back to the parameters (for an immersion
`F` this is `√det (DFᵀ DF) dx`). We only use that `μ` is finite on compact sets and gives
positive mass to every nonempty open set. Let `H : E → ℝⁿ` (more generally, valued in a real
inner product space) be the mean curvature vector of the patch, continuous on `U`.

The first variation formula of the Differential Geometry Stacks Project (ricciflow.org,
minimal submanifolds, section "variation") says: for a smooth variation field `X` with compact
support in `U`, the area `A_X(t)` of the varied patch `F + tX` satisfies
`A_X'(0) = -∫ ⟨H, X⟩ dμ`.
The surface is *stationary* (minimal) when `A_X'(0) = 0` for every such `X`.

The main result `hasDerivAt_zero_iff_meanCurvature_eq_zero` takes the first variation formula
as a hypothesis and proves: the patch is stationary if and only if `H = 0` on `U`.
The analytic content is the fundamental lemma of the calculus of variations, in vector form,
`forall_integral_inner_eq_zero_iff`: if `∫ ⟨H, X⟩ dμ = 0` for all smooth compactly supported
fields `X`, then `H = 0` on `U`. Its proof tests `H` against `X = g • v` for a scalar bump
`g` and a fixed vector `v`: Mathlib's scalar lemma
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` gives `⟨H, v⟩ = 0` almost everywhere on
`U`; continuity of `H` and positivity of `μ` on open sets upgrade this to every point; and
`v = H(x)` gives `|H(x)|² = 0`.

The formula `A_X'(0) = -∫ ⟨H, X⟩ dμ` itself is not proved here. The matrix form
`A'(0) = ∫ √det G · tr (G⁻¹ DᵀE) dμ` over a compact domain is
`RicciFlow.MeasureTheory.FirstVariationIntegral.hasDerivAt_integral_sqrt_det_gram_add_smul`;
the identification of its integrand with `-⟨H, X⟩` (after integrating the tangential part by
parts) is still to be formalized.
-/

open MeasureTheory

open scoped ContDiff

namespace RicciFlow.MeasureTheory.MinimalIffMeanCurvatureZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Fundamental lemma of the calculus of variations, vector form.** Let `U ⊆ E` be open, `μ`
a measure finite on compact sets and positive on nonempty open sets, and `H : E → F` continuous
on `U`. Then `∫ ⟨H, X⟩ dμ = 0` for every smooth `X : E → F` with compact support inside `U`
if and only if `H = 0` on `U`.
Local finiteness of `μ` makes `⟨H, v⟩` locally integrable on `U`, so the integrals are genuine
(for `μ = ∞ · Lebesgue` every such integral is `0` by convention and the lemma fails).
Positivity of `μ` on open sets and continuity of `H` turn "zero almost everywhere" into
"zero at every point of `U`". Openness of `U` is what lets bumps concentrate at each point. -/
theorem forall_integral_inner_eq_zero_iff (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) {H : E → F} (hH : ContinuousOn H U) :
    (∀ X : E → F, ContDiff ℝ ∞ X → HasCompactSupport X → tsupport X ⊆ U →
      ∫ x, inner ℝ (H x) (X x) ∂μ = 0) ↔ ∀ x ∈ U, H x = 0 := by
  constructor
  · intro h
    -- Each component `⟨H, v⟩` vanishes on `U`.
    have hv : ∀ v : F, ∀ x ∈ U, inner ℝ (H x) v = 0 := by
      intro v
      have hcont : ContinuousOn (fun x => inner ℝ (H x) v) U := hH.inner continuousOn_const
      have hae : ∀ᵐ x ∂μ, x ∈ U → inner ℝ (H x) v = 0 := by
        refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (hcont.locallyIntegrableOn hU.measurableSet) fun g hg hgc hgU => ?_
        have hX := h (fun x => g x • v) (hg.smul contDiff_const) hgc.smul_right
          ((tsupport_smul_subset_left g fun _ => v).trans hgU)
        simpa only [inner_smul_right, smul_eq_mul] using hX
      have hae' : (fun x => inner ℝ (H x) v) =ᵐ[μ.restrict U] fun _ => (0 : ℝ) :=
        (ae_restrict_iff' hU.measurableSet).2 hae
      exact fun x hx => Measure.eqOn_open_of_ae_eq hae' hU hcont continuousOn_const hx
    -- Test against `v = H x`.
    intro x hx
    exact inner_self_eq_zero.mp (hv (H x) x hx)
  · intro h X _ _ hXU
    have hz : ∀ x, inner ℝ (H x) (X x) = 0 := by
      intro x
      by_cases hx : x ∈ U
      · simp [h x hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hXU h')]
    simp [hz]

/-- **Stationary if and only if the mean curvature vanishes.** Suppose the first variation
formula holds: for every smooth variation field `X` with compact support in the open set `U`,
the area `A X t` of the varied patch has derivative `-∫ ⟨H, X⟩ dμ` at `t = 0`. Then the patch
is stationary, `(A X)'(0) = 0` for every such `X`, if and only if the mean curvature vector
`H` vanishes on `U`. The sign of the formula plays no role, only its linearity in `X`.
The hypotheses on `μ`, `U` and `H` are those of `forall_integral_inner_eq_zero_iff`. -/
theorem hasDerivAt_zero_iff_meanCurvature_eq_zero (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) {H : E → F} (hH : ContinuousOn H U)
    (A : (E → F) → ℝ → ℝ)
    (hA : ∀ X : E → F, ContDiff ℝ ∞ X → HasCompactSupport X → tsupport X ⊆ U →
      HasDerivAt (A X) (-∫ x, inner ℝ (H x) (X x) ∂μ) 0) :
    (∀ X : E → F, ContDiff ℝ ∞ X → HasCompactSupport X → tsupport X ⊆ U →
      HasDerivAt (A X) 0 0) ↔ ∀ x ∈ U, H x = 0 := by
  rw [← forall_integral_inner_eq_zero_iff μ hU hH]
  constructor
  · intro h X hX hXc hXU
    exact neg_eq_zero.mp ((hA X hX hXc hXU).unique (h X hX hXc hXU))
  · intro h X hX hXc hXU
    have hd := hA X hX hXc hXU
    rwa [h X hX hXc hXU, neg_zero] at hd

end RicciFlow.MeasureTheory.MinimalIffMeanCurvatureZero
