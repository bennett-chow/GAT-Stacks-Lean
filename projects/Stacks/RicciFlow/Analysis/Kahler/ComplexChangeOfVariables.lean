/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Complex Jacobians and the blow-up chart change of variables

**Complex Jacobians.** Let `V` be a complex vector space and `f : V → V` a `ℂ`-linear map.
Regard `f` as a real-linear map of the underlying real space. Its real determinant is the
squared modulus of its complex determinant:
`det_ℝ f = |det_ℂ f|²`. For `n = 1` this is the familiar fact that multiplication by
`a + i b` acts on `ℝ²` by `[[a, -b], [b, a]]`, with determinant `a² + b²`.
Mathlib proves the general statement as `det_ℝ f = N_{ℂ/ℝ}(det_ℂ f)`
(`LinearMap.det_restrictScalars`), and `N_{ℂ/ℝ}(w) = |w|²` (`Algebra.norm_complex_apply`).

**The blow-up chart.** Let `q : ℂ² → ℂ²`, `q(x, z) = (x, x z)`, be the standard chart of the
blow-up of `ℂ²` at the origin, and let `U = {(x, z) : x ≠ 0}`.

* `q` maps `U` bijectively onto `U`, with inverse `(x, y) ↦ (x, y / x)`.
* The complex differential is `Dq(x, z) = [[1, 0], [z, x]]`, with `det_ℂ Dq = x`.
  So the real Jacobian determinant of `q` is `|x|²` at every point, including `x = 0`.
* Change of variables on the regular locus: for every `g : ℂ² → E`,
  `∫_U g dλ = ∫_U |x|² g(x, x z) dλ(x, z)`, where `λ` is Lebesgue measure on `ℂ² = ℝ⁴`.
  No integrability hypothesis is needed: both sides are integrable or neither is,
  and Lean's integral of a non-integrable function is `0`.

The set `U` matters. On the exceptional line `x = 0` the chart collapses `{0} × ℂ` to the
origin, so `q` is not injective there and its Jacobian vanishes.

Source: Differential Geometry Stacks Project,
`/threetheorems/complex-geometry/complex-algebraic-geometry/#blow-up` (pulling back a volume
form by the blow-up chart on the regular locus).
-/

namespace RicciFlow.Kahler

/-- **Real determinant of a complex-linear map.** For a `ℂ`-linear endomorphism `f` of a
complex vector space `V`, the determinant of `f` as a real-linear map equals `|det_ℂ f|²`.
The real structure on `V` is any one compatible with the complex one (`IsScalarTower ℝ ℂ V`).
If `V` is infinite-dimensional, both determinants are `1` by Mathlib's convention. -/
theorem det_restrictScalars_eq_normSq {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (f : V →ₗ[ℂ] V) :
    LinearMap.det (f.restrictScalars ℝ) = Complex.normSq (LinearMap.det f) := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- The `ℂ`-linear differential of the blow-up chart `q(x, z) = (x, x z)` at `p = (x, z)`:
`(h, k) ↦ (h, x k + z h)`, with matrix `[[1, 0], [z, x]]`. -/
noncomputable def blowupChartDiff (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- The blow-up chart `q(x, z) = (x, x z)` has complex derivative `blowupChartDiff p` at
every point `p`. -/
theorem hasFDerivAt_blowupChart (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => (q.1, q.1 * q.2)) (blowupChartDiff p) p := by
  exact (hasFDerivAt_fst (𝕜 := ℂ) (p := p)).prodMk
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).mul (hasFDerivAt_snd (𝕜 := ℂ) (p := p)))

/-- The complex Jacobian determinant of the blow-up chart at `(x, z)` is `x`. -/
theorem det_blowupChartDiff (p : ℂ × ℂ) :
    LinearMap.det (blowupChartDiff p : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) = p.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, blowupChartDiff]

/-- **Real Jacobian of the blow-up chart.** The real derivative of `q(x, z) = (x, x z)`,
viewed on `ℂ² = ℝ⁴`, has determinant `|x|²`. It is the complex derivative with scalars
restricted to `ℝ`, so `det_ℝ = |det_ℂ|² = |x|²`. -/
theorem det_fderiv_blowupChart (p : ℂ × ℂ) :
    (fderiv ℝ (fun q : ℂ × ℂ => (q.1, q.1 * q.2)) p).det = Complex.normSq p.1 := by
  rw [((hasFDerivAt_blowupChart p).restrictScalars ℝ).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, det_restrictScalars_eq_normSq,
    det_blowupChartDiff]

/-- The blow-up chart `q(x, z) = (x, x z)` maps the regular locus `{x ≠ 0}` bijectively onto
itself. Injectivity cancels `x ≠ 0`; the preimage of `(x, y)` is `(x, y / x)`. -/
theorem blowupChart_bijOn :
    Set.BijOn (fun p : ℂ × ℂ => (p.1, p.1 * p.2)) {p : ℂ × ℂ | p.1 ≠ 0}
      {p : ℂ × ℂ | p.1 ≠ 0} := by
  refine ⟨fun p hp => hp, ?_, ?_⟩
  · rintro ⟨x, z⟩ hx ⟨x', z'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_left_cancel₀ hx h
  · rintro ⟨x, y⟩ hx
    refine ⟨(x, y / x), hx, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact mul_div_cancel₀ y hx

/-- **Change of variables by the blow-up chart on the regular locus.** For every function
`g : ℂ² → E` and Lebesgue measure on `ℂ² = ℝ⁴`,
`∫_{x ≠ 0} g = ∫_{x ≠ 0} |x|² g(x, x z)`. The weight `|x|²` is the real Jacobian
(`det_fderiv_blowupChart`); the domain is preserved by `blowupChart_bijOn`. -/
theorem integral_blowupChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ × ℂ → E) :
    ∫ p in {p : ℂ × ℂ | p.1 ≠ 0}, g p ∂MeasureTheory.volume =
      ∫ p in {p : ℂ × ℂ | p.1 ≠ 0}, Complex.normSq p.1 • g (p.1, p.1 * p.2)
        ∂MeasureTheory.volume := by
  have hU : MeasurableSet {p : ℂ × ℂ | p.1 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have : (MeasureTheory.volume : MeasureTheory.Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have key := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := MeasureTheory.volume) hU
    (fun p _ => ((hasFDerivAt_blowupChart p).restrictScalars ℝ).hasFDerivWithinAt)
    blowupChart_bijOn.injOn g
  rw [blowupChart_bijOn.image_eq] at key
  rw [key]
  congr 1 with p
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    det_restrictScalars_eq_normSq, det_blowupChartDiff, abs_of_nonneg (Complex.normSq_nonneg _)]

end RicciFlow.Kahler
