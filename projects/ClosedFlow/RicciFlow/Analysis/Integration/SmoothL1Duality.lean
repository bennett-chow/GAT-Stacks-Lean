/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # L1 duality using bounded smooth tests -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Integration

private theorem regularized_sign_bounds {ε x : ℝ} (hε : 0 < ε) :
    |x / Real.sqrt (x ^ 2 + ε ^ 2)| ≤ 1 ∧
      |x| ≤ (x / Real.sqrt (x ^ 2 + ε ^ 2)) * x + ε := by
  let s := Real.sqrt (x ^ 2 + ε ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε))
  have hsq : s ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hx : |x| ≤ s := by nlinarith only [hsq, sq_abs x, abs_nonneg x, hs, sq_nonneg ε]
  have hεs : ε ≤ s := by nlinarith only [hsq, sq_nonneg x, hε, hs]
  constructor
  · rw [abs_div, abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (by simpa only [one_mul] using hx)
  · apply sub_le_iff_le_add.mp
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_right hx hs.le
    have he := mul_le_mul_of_nonneg_left hεs hε.le
    nlinarith only [hh, he, hsq]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A uniform upper bound against all smooth tests valued in `[-1,1]`
controls the L1 norm of a smooth real function. The measure may be any
finite Borel measure; no full-support or probability assumption is needed. -/
theorem integral_abs_le_of_bounded_smooth_tests
    (μ : Measure M) [IsFiniteMeasure μ] {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {C : ℝ} (h : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → (∀ x, |ψ x| ≤ 1) →
      (∫ x, ψ x * v x ∂μ) ≤ C) :
    (∫ x, |v x| ∂μ) ≤ C := by
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η / (μ.real univ + 1)
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hε : 0 < ε := div_pos hη (by positivity)
  let s := fun x => Real.sqrt ((v x) ^ 2 + ε ^ 2)
  let ψ := fun x => v x / s x
  have hpos (x : M) : 0 < (v x) ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := fun x =>
    (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (((hv.pow 2).add contMDiff_const) x)
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := hv.div₀ hs
    (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')
  have hb (x : M) : |ψ x| ≤ 1 ∧ |v x| ≤ ψ x * v x + ε :=
    regularized_sign_bounds hε
  have hh := h ψ hψ (fun x => (hb x).1)
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound := integral_mono (hi hv.continuous.abs)
    ((hi (hψ.continuous.mul hv.continuous)).add
      (show Integrable (fun _ : M => ε) μ from integrable_const ε)) (fun x => (hb x).2)
  erw [integral_add (hi (hψ.continuous.mul hv.continuous)) (integrable_const ε),
    integral_const] at hbound
  change (∫ x, |v x| ∂μ) ≤ (∫ x, ψ x * v x ∂μ) + μ.real univ * ε at hbound
  have herror : μ.real univ * ε ≤ η := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < μ.real univ + 1)).mpr
    nlinarith only [hη]
  linarith only [hbound, hh, herror]

end RicciFlow.Analysis.Integration
