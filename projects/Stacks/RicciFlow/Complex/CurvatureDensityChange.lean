/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# How the conformal density changes under a holomorphic change of chart

Source page: `complex-geometry/kahler-geometry/riemann-surfaces.html` ("Metrics, curvature and
area on a Riemann surface"), the paragraph `#curvature-density-change`.

In a holomorphic chart `z = x + iy` a Hermitian metric on a Riemann surface is `a (dx² + dy²)`
with real density `a > 0`, and its area form is `ω = a dx ∧ dy`. Let `z = z(w)` be a holomorphic
transition with `z'(w) ≠ 0`.

* **Density change.** The real Jacobian of `z` is `|z'|²` (`det_fderiv_real`); this is why the
  new density is `a_w = a_z(z(w)) |z'(w)|²`. The theorems below take this formula as their
  hypothesis on `a_w`; its derivation from the pulled-back area form is not formalized. Then
  `log a_w = log a_z ∘ z + log |z'|²` (`log_density_change`).
* **The added term is harmonic.** Near any point, `z' = e^h` with `h` holomorphic
  (`exists_local_log`, the page's branch argument), and `log |e^h|² = 2 Re h` (`log_normSq_exp`),
  so `log |z'|²` is harmonic (`harmonicAt_log_normSq_deriv`). The page phrases this as the
  vanishing of the mixed Hessian, which is the same condition since `Δ = 4 ∂_w ∂_{\bar w}`; that
  form is not stated in Lean.
* **Consequences proved here.** The flat Laplacian of `log a_w` equals that of `log a_z ∘ z`
  (`laplacian_log_density_change`). With the conformal chain rule
  `Δ (u ∘ z) = |z'|² (Δ u) ∘ z` (`laplacian_comp_holomorphic`), the Gaussian curvature
  `K = -(1/(2a)) Δ log a` (`gaussCurv`) is the same in both charts (`gaussCurv_chart_invariant`).

The page's conclusion, that the local two-forms `-dd^c log a` agree on overlaps, is the
statement that `Δ_w log a_w du ∧ dv` is the pullback of `Δ_z log a_z dx ∧ dy`, i.e. that
`Δ_w log a_w = |z'|² (Δ_z log a_z) ∘ z`. That identity is not stated as a separate theorem here;
it is the combination of `laplacian_log_density_change` and `laplacian_comp_holomorphic` used in
the proof of `gaussCurv_chart_invariant`. The two-form statement itself, and the identification
with the Ricci form via the log-determinant formula, are not proved here. Everything is local and
uses Mathlib only (`InnerProductSpace.laplacian`, `HarmonicAt`, `AnalyticAt`).
-/

open Filter Topology InnerProductSpace Laplacian

namespace RicciFlow.Complex.CurvatureDensityChange

/-- **The real Jacobian of a holomorphic map is `|z'|²`.** If `z : ℂ → ℂ` has complex derivative
`z'` at `w`, its real derivative is multiplication by `z' = p + iq`, the real-linear map with matrix
`[[p, -q], [q, p]]`, whose determinant is `p² + q² = |z'|²`. This is why the real density of the
area form `a dx ∧ dy` picks up the factor `|z'(w)|²` under the substitution `dz = z'(w) dw`. -/
theorem det_fderiv_real {z : ℂ → ℂ} {z' w : ℂ} (hz : HasDerivAt z z' w) :
    (fderiv ℝ z w).det = Complex.normSq z' := by
  rw [(hz.hasFDerivAt.restrictScalars ℝ).fderiv]
  have h : (((ContinuousLinearMap.toSpanSingleton ℂ z').restrictScalars ℝ :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ z' := by
    ext x
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_eq]
  rfl

/-- **The logarithm of the new density.** With `a_w = a_z(z(w)) |z'(w)|²`, the logarithm of the new
density is the pulled-back old logarithm plus `log |z'(w)|²`. Positivity of `a_z` and `z' ≠ 0` make
both factors positive, so the logarithm of the product splits. -/
theorem log_density_change {z' : ℂ} (aZ : ℝ) (ha : 0 < aZ) (hz' : z' ≠ 0) :
    Real.log (aZ * Complex.normSq z') = Real.log aZ + Real.log (Complex.normSq z') :=
  Real.log_mul ha.ne' (Complex.normSq_pos.2 hz').ne'

/-- **A local holomorphic logarithm** (the page's branch argument). If `f` is analytic at `w₀` and
`f(w₀) ≠ 0`, then near `w₀` the quotient `f(w)/f(w₀)` lies close to `1`, inside the slit plane where
the principal logarithm is holomorphic. So `h(w) = log (f(w)/f(w₀)) + log f(w₀)` is analytic at
`w₀`, and `e^{h(w)} = f(w)` wherever `f(w) ≠ 0`, which holds near `w₀` by continuity. -/
theorem exists_local_log {f : ℂ → ℂ} {w₀ : ℂ} (hf : AnalyticAt ℂ f w₀) (hf0 : f w₀ ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h w₀ ∧ ∀ᶠ w in 𝓝 w₀, Complex.exp (h w) = f w := by
  refine ⟨fun w => Complex.log (f w / f w₀) + Complex.log (f w₀), ?_, ?_⟩
  · refine AnalyticAt.add (AnalyticAt.clog (hf.div analyticAt_const hf0) ?_) analyticAt_const
    simp [div_self hf0]
  · filter_upwards [hf.continuousAt.eventually_ne hf0] with w hw
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hw hf0), Complex.exp_log hf0,
      div_mul_cancel₀ _ hf0]

/-- `log |e^h|² = 2 Re h`, since `|e^h| = e^{Re h}`. -/
theorem log_normSq_exp (h : ℂ) : Real.log (Complex.normSq (Complex.exp h)) = 2 * h.re := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, Real.log_pow, Real.log_exp]
  norm_num

/-- **The added function is harmonic.** If the transition `z` is holomorphic at `w₀` with
`z'(w₀) ≠ 0`, then `log |z'|²` is harmonic near `w₀` (Mathlib's `HarmonicAt`: `C²` with vanishing
Laplacian on a neighborhood). Proof as on the page: `z'` is analytic, so near `w₀` it equals `e^h`
with `h` holomorphic (`exists_local_log`), and `log |z'|² = 2 Re h` (`log_normSq_exp`); the real
part of a holomorphic function is harmonic. (Since `Δ = 4 ∂_w ∂_{\bar w}`, this is the page's
vanishing mixed Hessian; that form is not stated in Lean.)
(Mathlib also proves directly that `log ‖f‖` is harmonic, `AnalyticAt.harmonicAt_log_norm`.) -/
theorem harmonicAt_log_normSq_deriv {z : ℂ → ℂ} {w₀ : ℂ} (hz : AnalyticAt ℂ z w₀)
    (hz' : deriv z w₀ ≠ 0) :
    HarmonicAt (fun w => Real.log (Complex.normSq (deriv z w))) w₀ := by
  obtain ⟨h, hh, hexp⟩ := exists_local_log hz.deriv hz'
  have heq : (fun w => Real.log (Complex.normSq (deriv z w))) =ᶠ[𝓝 w₀]
      (2 : ℝ) • fun w => (h w).re := by
    filter_upwards [hexp] with w hw
    simp [← hw, log_normSq_exp]
  rw [harmonicAt_congr_nhds heq]
  exact hh.harmonicAt_re.const_smul

/-- **The flat Laplacian sees only the pulled-back term.** Suppose near `w₀` the new density is
`a_w = (a_z ∘ z) |z'|²`, with `z` holomorphic at `w₀`, `z'(w₀) ≠ 0`, and `a_z` positive near `z(w₀)`
and `C²` at `z(w₀)`. Then `Δ log a_w (w₀) = Δ (log a_z ∘ z) (w₀)`, where `Δ = ∂²/∂u² + ∂²/∂v²` in
`w = u + iv`. The positivity gives `log a_w = log a_z ∘ z + log |z'|²` near `w₀`; the `C²`
hypothesis makes the first term `C²`, so the Laplacian is additive; the second term is harmonic
(`harmonicAt_log_normSq_deriv`) and contributes zero. -/
theorem laplacian_log_density_change {z : ℂ → ℂ} {aZ aW : ℂ → ℝ} {w₀ : ℂ}
    (hz : AnalyticAt ℂ z w₀) (hz' : deriv z w₀ ≠ 0)
    (haZ : ∀ᶠ p in 𝓝 (z w₀), 0 < aZ p) (haZ2 : ContDiffAt ℝ 2 aZ (z w₀))
    (haW : ∀ᶠ w in 𝓝 w₀, aW w = aZ (z w) * Complex.normSq (deriv z w)) :
    Δ (fun w => Real.log (aW w)) w₀ = Δ (fun w => Real.log (aZ (z w))) w₀ := by
  have hharm := harmonicAt_log_normSq_deriv hz hz'
  have hpos : ∀ᶠ w in 𝓝 w₀, 0 < aZ (z w) := hz.continuousAt.eventually haZ
  have hne : ∀ᶠ w in 𝓝 w₀, deriv z w ≠ 0 := hz.deriv.continuousAt.eventually_ne hz'
  have heq : (fun w => Real.log (aW w)) =ᶠ[𝓝 w₀]
      (fun w => Real.log (aZ (z w))) + fun w => Real.log (Complex.normSq (deriv z w)) := by
    filter_upwards [haW, hpos, hne] with w h1 h2 h3
    simp only [Pi.add_apply, h1]
    exact log_density_change _ h2 h3
  have hC : ContDiffAt ℝ 2 (fun w => Real.log (aZ (z w))) w₀ :=
    (haZ2.comp w₀ (hz.contDiffAt.restrict_scalars ℝ)).log hpos.self_of_nhds.ne'
  rw [(laplacian_congr_nhds heq).self_of_nhds, hC.laplacian_add hharm.1, hharm.2.self_of_nhds,
    Pi.zero_apply, add_zero]

/-- Real derivative of a complex-differentiable map is multiplication by its complex
derivative. -/
private lemma hasFDerivAt_real_of_hasDerivAt {f : ℂ → ℂ} {f' x : ℂ} (h : HasDerivAt f f' x) :
    HasFDerivAt (𝕜 := ℝ) f (f' • (1 : ℂ →L[ℝ] ℂ)) x := by
  have := h.hasFDerivAt.restrictScalars ℝ
  convert this using 1
  ext v
  simp [mul_comm]

/-- Second-order chain rule along a direction `v`. -/
private lemma iteratedFDeriv_two_comp_holomorphic {z : ℂ → ℂ} {u : ℂ → ℝ} {w : ℂ}
    (hz : AnalyticAt ℂ z w) (hu : ContDiffAt ℝ 2 u (z w)) (v : ℂ) :
    iteratedFDeriv ℝ 2 (u ∘ z) w ![v, v] =
      fderiv ℝ (fderiv ℝ u) (z w) (deriv z w * v) (deriv z w * v)
        + fderiv ℝ u (z w) (deriv (deriv z) w * v * v) := by
  have hzA : ∀ᶠ y in 𝓝 w, AnalyticAt ℂ z y := hz.eventually_analyticAt
  have huD : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ u (z y) :=
    hz.continuousAt.tendsto.eventually
      ((hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have hg2 : ContDiffAt ℝ 2 (u ∘ z) w := hu.comp w (hz.contDiffAt.restrict_scalars ℝ)
  have hφ : (fun y => fderiv ℝ (u ∘ z) y v) =ᶠ[𝓝 w]
      fun y => fderiv ℝ u (z y) (deriv z y * v) := by
    filter_upwards [hzA, huD] with y hy hyu
    rw [fderiv_comp y hyu (hy.differentiableAt.restrictScalars ℝ),
      (hasFDerivAt_real_of_hasDerivAt hy.differentiableAt.hasDerivAt).fderiv]
    simp [mul_comm]
  have hA : HasFDerivAt (fun y => fderiv ℝ u (z y))
      ((fderiv ℝ (fderiv ℝ u) (z w)).comp (deriv z w • (1 : ℂ →L[ℝ] ℂ))) w :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_real_of_hasDerivAt hz.differentiableAt.hasDerivAt)
  have hB : HasFDerivAt (fun y => deriv z y * v)
      ((deriv (deriv z) w * v) • (1 : ℂ →L[ℝ] ℂ)) w :=
    hasFDerivAt_real_of_hasDerivAt
      (hz.deriv.differentiableAt.hasDerivAt.mul_const v)
  have hφd := (hA.clm_apply hB).fderiv
  have hD : fderiv ℝ (fderiv ℝ (u ∘ z)) w v v =
      fderiv ℝ (fun y => fderiv ℝ (u ∘ z) y v) w v := by
    rw [fderiv_clm_apply ((hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (differentiableAt_const v)]
    simp
  rw [iteratedFDeriv_two_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hD, hφ.fderiv_eq, hφd]
  simp only [_root_.add_apply]
  simp [mul_comm]
  ring

/-- **The conformal chain rule.** For `z` holomorphic at `w` and `u` real-valued and `C²` at
`z(w)`, `Δ (u ∘ z) (w) = |z'(w)|² (Δ u)(z(w))`. The real derivative of `z` is multiplication by
`z'`, a rotation followed by a dilation by `|z'|`, which multiplies the trace of the Hessian by
`|z'|²`; the first-order term `Du (z'' v²)` cancels between `v = 1` and `v = i`. -/
theorem laplacian_comp_holomorphic {z : ℂ → ℂ} {u : ℂ → ℝ} {w : ℂ}
    (hz : AnalyticAt ℂ z w) (hu : ContDiffAt ℝ 2 u (z w)) :
    Δ (u ∘ z) w = Complex.normSq (deriv z w) * Δ u (z w) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_comp_holomorphic hz hu, iteratedFDeriv_two_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  have hs := hsymm 1 Complex.I
  set L := fderiv ℝ (fderiv ℝ u) (z w)
  set c := deriv z w
  have h1 : c * 1 = c.re • (1 : ℂ) + c.im • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : c * Complex.I = (-c.im) • (1 : ℂ) + c.re • Complex.I := by
    apply Complex.ext <;> simp
  have h3 : deriv (deriv z) w * Complex.I * Complex.I = -(deriv (deriv z) w * 1 * 1) := by
    simp [mul_assoc]
  rw [h1, h2, h3, map_neg]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Complex.normSq_apply]
  rw [hs]
  ring


/-- The Gaussian curvature `K = -(1/(2a)) Δ log a` of the conformal metric `a (du² + dv²)` in a
holomorphic chart, `Δ = ∂²/∂u² + ∂²/∂v²` the flat Laplacian (Mathlib's `Δ` on `ℂ = ℝ²`). The formula
is the page's definition here (its next section derives it from `Ric = K g`). -/
noncomputable def gaussCurv (a : ℂ → ℝ) (p : ℂ) : ℝ :=
  -(1 / (2 * a p)) * Δ (fun q => Real.log (a q)) p

/-- **The curvature does not depend on the chart.** If `a_w = (a_z ∘ z) |z'|²` near `w₀`, with `z`
holomorphic at `w₀`, `z'(w₀) ≠ 0`, and `a_z` positive near `z(w₀)` and `C²` at `z(w₀)`, then
`K_w(w₀) = K_z(z(w₀))`. By `laplacian_log_density_change` and the conformal chain rule,
`Δ log a_w (w₀) = |z'(w₀)|² (Δ log a_z)(z(w₀))`, and `a_w(w₀) = a_z(z(w₀)) |z'(w₀)|²`: the two
factors `|z'(w₀)|²` cancel. -/
theorem gaussCurv_chart_invariant {z : ℂ → ℂ} {aZ aW : ℂ → ℝ} {w₀ : ℂ}
    (hz : AnalyticAt ℂ z w₀) (hz' : deriv z w₀ ≠ 0)
    (haZ : ∀ᶠ p in 𝓝 (z w₀), 0 < aZ p) (haZ2 : ContDiffAt ℝ 2 aZ (z w₀))
    (haW : ∀ᶠ w in 𝓝 w₀, aW w = aZ (z w) * Complex.normSq (deriv z w)) :
    gaussCurv aW w₀ = gaussCurv aZ (z w₀) := by
  have hlog : ContDiffAt ℝ 2 (fun q => Real.log (aZ q)) (z w₀) :=
    haZ2.log haZ.self_of_nhds.ne'
  have hchain := laplacian_comp_holomorphic hz hlog
  have hn : 0 < Complex.normSq (deriv z w₀) := Complex.normSq_pos.2 hz'
  have ha : 0 < aZ (z w₀) := haZ.self_of_nhds
  unfold gaussCurv
  rw [laplacian_log_density_change hz hz' haZ haZ2 haW, haW.self_of_nhds]
  change -(1 / (2 * (aZ (z w₀) * Complex.normSq (deriv z w₀)))) *
      Δ ((fun q => Real.log (aZ q)) ∘ z) w₀ = _
  rw [hchain]
  field_simp

end RicciFlow.Complex.CurvatureDensityChange
