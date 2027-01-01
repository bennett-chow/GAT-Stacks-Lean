/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Decay of the soliton error for the normalized Ricci flow on a surface

Source: DG Stacks, *Ricci flow on surfaces, the limit*,
`/threetheorems/riemannian-geometry/ricci-flow/surfaces/limit.html`
(sections `#trace-calculation`, `#soliton-error`, `#decay`, `#damping`, `#lengths`,
`#ellipses`).

On a surface the Ricci tensor is `(R/2) g`. Write `H = Hess f` for the Hessian of the
Ricci potential, normalized so that `R - 1 = -Δf` (the normalized flow has average
curvature `1`). The *soliton error* is `M = Ric + Hess f - ½ g`; it vanishes exactly on a
gradient shrinking soliton. This file checks the scalar and `2 × 2` algebra of the page's
argument, in an orthonormal frame at one point (so `g` is the identity matrix):

* `solitonError_traceFree`: `M = H - (Δf/2) g`, so `M` is the trace-free part of `H`.
* `traceFree_sq`: a symmetric trace-free `2 × 2` matrix squares to `(|M|²/2) g`, and its
  quadratic form is bounded by `(|M|/√2) |v|² ≤ |M| |v|²`.
* `antitoneOn_damped`, `decay_of_deriv_le`: a differentiable scalar comparison. If
  `Q' ≤ -2c Q` then `e^{2ct} Q` decreases, so `Q(t) ≤ e^{-2ct} Q(0)` and
  `√Q(t) ≤ e^{-ct} √Q(0)`. This is not how the book bounds `Q(t) = max_x |A(x, t)|²`: the
  maximum principle gives `e^{2ct} Q(t) ≤ Q(0)` directly, working at a spatial maximum with the
  time derivative at a fixed point. The maximum need not be differentiable in `t` even when the
  competing functions are smooth: `max(3 - 2t, 2 - t)` has a corner at `t = 1`.
* `damped_heat_nonpos`: the algebra used in the book's maximum principle argument, turning
  `□|A|² = -2G - 2R|A|²` with `G ≥ 0` and `R ≥ c` into a nonpositive damped quantity.
* `growth_before_positivity`: if `R ≥ -d e^{-t}` the growth factor is at most `e^d`.
* `integral_exp_decay`, `log_length_cauchy`: an exponentially decaying rate has integrable
  first power, so log lengths are uniformly Cauchy and converge.
* `exponential_ellipse`, `reciprocal_ellipse`: the page's two ellipses. The rates
  `½ e^{-t}` and `1/(2(1+t))` both have finite square integral (`1/8` and `1/4`), but the
  first axis tends to `√e` while the second, `√(1+t)`, tends to infinity. So
  square-integrability of the rate alone does not give convergence. Absolute integrability
  suffices; for the nonnegative rates of the example it is also necessary, but a signed rate
  can cancel: `L(t) = sin t / (1 + t)` has `e^L → 1` although `∫₀^∞ |L'| = ∞`.

The geometric inputs (the evolution equation of `|A|²`, the maximum principle, the lower
curvature bound of the positive case, and the passage from a pointwise rate to lengths of
curves) are supplied in the text and are not proved here.
-/

namespace RicciFlow.Geometry.SolitonErrorDecay

open Filter Topology

/-- **Trace calculation** (`#trace-calculation`). Work at one point in an orthonormal
frame, so the metric is the identity matrix `1`. On a surface `Ric = (R/2) g`. Let `H` be
the Hessian of the potential `f` and suppose `R - 1 = -trace H` (that is, `R - 1 = -Δf`).
Then the soliton error `M = (R/2) g + H - ½ g` equals `H - (Δf/2) g`, the trace-free part
of `H`, and `trace M = 0`. The hypothesis `hR` is what removes `R` from the formula.
Symmetry of `H` is not needed for this identity. -/
theorem solitonError_traceFree (H : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ)
    (hR : R - 1 = -Matrix.trace H) :
    (R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + H - (1 / 2 : ℝ) • 1 =
        H - (Matrix.trace H / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      Matrix.trace (H - (Matrix.trace H / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have hcoef : R / 2 - 1 / 2 = -(Matrix.trace H / 2) := by linarith
  constructor
  · calc (R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + H - (1 / 2 : ℝ) • 1
        = H + (R / 2 - 1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [sub_smul]; abel
      _ = H - (Matrix.trace H / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hcoef, neg_smul, ← sub_eq_add_neg]
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring

/-- **Square of a trace-free symmetric `2 × 2` matrix** (`#trace-calculation`, `#decay`).
Let `M` be symmetric (`hM`) and trace-free (`h0`), so `M = [[a, b], [b, -a]]`. Write
`|M|² = ∑ᵢⱼ Mᵢⱼ²` for the squared Frobenius norm (the norm induced by `g`). Then
`M * M = (a² + b²) • 1`, `a² + b² = |M|²/2`, and for every vector `v`,
`|vᵀ M v| ≤ (|M|/√2) |v|² ≤ |M| |v|²`, where `|v|² = v ⬝ᵥ v`.
The first bound is Cauchy–Schwarz for `a (x² - y²) + b (2xy)`, using
`(x² - y²)² + (2xy)² = (x² + y²)²`. -/
theorem traceFree_sq (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : Matrix.IsSymm M)
    (h0 : Matrix.trace M = 0) :
    M * M = (M 0 0 ^ 2 + M 0 1 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      M 0 0 ^ 2 + M 0 1 ^ 2 = (∑ i, ∑ j, M i j ^ 2) / 2 ∧
      ∀ v : Fin 2 → ℝ,
        |dotProduct v (Matrix.mulVec M v)| ≤
            Real.sqrt ((∑ i, ∑ j, M i j ^ 2) / 2) * dotProduct v v ∧
          Real.sqrt ((∑ i, ∑ j, M i j ^ 2) / 2) * dotProduct v v ≤
            Real.sqrt (∑ i, ∑ j, M i j ^ 2) * dotProduct v v := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  have h11 : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at h0; linarith
  have hF : (∑ i, ∑ j, M i j ^ 2) / 2 = M 0 0 ^ 2 + M 0 1 ^ 2 := by
    simp only [Fin.sum_univ_two, h10, h11]
    ring
  refine ⟨?_, hF.symm, fun v => ⟨?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11] <;> ring
  · have hq : dotProduct v (Matrix.mulVec M v) =
        M 0 0 * (v 0 ^ 2 - v 1 ^ 2) + M 0 1 * (2 * v 0 * v 1) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10, h11]
      ring
    have hv : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    rw [hq, hv, hF, ← Real.sqrt_sq_eq_abs]
    -- Cauchy–Schwarz in the plane, with `(x² - y²)² + (2xy)² = (x² + y²)²`.
    have hid : (M 0 0 ^ 2 + M 0 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ^ 2 -
        (M 0 0 * (v 0 ^ 2 - v 1 ^ 2) + M 0 1 * (2 * v 0 * v 1)) ^ 2 =
        (M 0 0 * (2 * v 0 * v 1) - M 0 1 * (v 0 ^ 2 - v 1 ^ 2)) ^ 2 := by ring
    have hsq := sq_nonneg (M 0 0 * (2 * v 0 * v 1) - M 0 1 * (v 0 ^ 2 - v 1 ^ 2))
    calc Real.sqrt ((M 0 0 * (v 0 ^ 2 - v 1 ^ 2) + M 0 1 * (2 * v 0 * v 1)) ^ 2)
        ≤ Real.sqrt ((M 0 0 ^ 2 + M 0 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [hid, hsq])
      _ = Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  · have hF0 : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)
    have hv0 : 0 ≤ dotProduct v v := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hv0

/-- **Damping factor** (`#damping`), as a differentiable scalar comparison. Let `Q : ℝ → ℝ` be
continuous on `[0, T]`, with derivative `Q'` on `(0, T)` satisfying `Q' ≤ -2c Q`. (In the text
`Q` is the maximum of `|A|²` over the surface, which need not be differentiable; there the
maximum principle gives `e^{2ct} Q(t) ≤ Q(0)` directly, see `damped_heat_nonpos`.) Then
`t ↦ e^{2ct} Q(t)` is antitone (nonincreasing) on `[0, T]`: its derivative is
`e^{2ct} (Q' + 2c Q) ≤ 0`. No sign of `c` or of `Q` is needed. -/
theorem antitoneOn_damped (Q Q' : ℝ → ℝ) (c T : ℝ) (hcont : ContinuousOn Q (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Q (Q' t) t)
    (hle : ∀ t ∈ Set.Ioo 0 T, Q' t ≤ -2 * c * Q t) :
    AntitoneOn (fun t => Real.exp (2 * c * t) * Q t) (Set.Icc 0 T) := by
  have hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun t => Real.exp (2 * c * t) * Q t)
      (Real.exp (2 * c * t) * (Q' t + 2 * c * Q t)) t := by
    intro t ht
    have hE : HasDerivAt (fun t => Real.exp (2 * c * t)) (Real.exp (2 * c * t) * (2 * c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c)).exp
    convert hE.mul (hderiv t ht) using 1
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle t ht])

/-- **Exponential decay** (`#decay`, `#damping`). Under the hypotheses of
`antitoneOn_damped`, for `t ∈ [0, T]` we get `Q(t) ≤ e^{-2ct} Q(0)` and
`√Q(t) ≤ e^{-ct} √Q(0)`. With `Q = sup |A|²` and `c > 0` this is the decay
`sup |A(t)| ≤ e^{-ct} sup |A(0)|` once `sup |A|²` satisfies the differential inequality. The
text instead obtains `e^{2ct} sup |A(t)|² ≤ sup |A(0)|²` directly by the maximum principle (not
proved here), from which the square-root bound follows the same way; with `c = 0` it only says
`Q(t) ≤ Q(0)`. -/
theorem decay_of_deriv_le (Q Q' : ℝ → ℝ) (c T t : ℝ) (hcont : ContinuousOn Q (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt Q (Q' s) s)
    (hle : ∀ s ∈ Set.Ioo 0 T, Q' s ≤ -2 * c * Q s) (ht : t ∈ Set.Icc 0 T) :
    Q t ≤ Real.exp (-2 * c * t) * Q 0 ∧
      Real.sqrt (Q t) ≤ Real.exp (-c * t) * Real.sqrt (Q 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmono := antitoneOn_damped Q Q' c T hcont hderiv hle h0 ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul] at hmono
  have h1 : Q t ≤ Real.exp (-2 * c * t) * Q 0 := by
    calc Q t = Real.exp (-2 * c * t) * (Real.exp (2 * c * t) * Q t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (-2 * c * t) * Q 0 :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
  refine ⟨h1, ?_⟩
  calc Real.sqrt (Q t) ≤ Real.sqrt (Real.exp (-2 * c * t) * Q 0) := Real.sqrt_le_sqrt h1
    _ = Real.exp (-c * t) * Real.sqrt (Q 0) := by
        rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
        ring_nf

/-- **Damped evolution, algebraic form** (`#damping`). Let `E` be the value of the heat
operator `(∂ₜ - Δ)` on `Q = |A|²`, given by the evolution equation `E = -2G - 2R Q`,
where `G ≥ 0` is the gradient term. Multiplying by the damping factor `e^{2ct}`,
`e^{2ct} E + 2c e^{2ct} Q = -2 e^{2ct} G + 2(c - R) e^{2ct} Q`, and this is `≤ 0` because
`G ≥ 0`, `Q ≥ 0` and `R ≥ c`. -/
theorem damped_heat_nonpos (E G R Q c t : ℝ) (hE : E = -2 * G - 2 * R * Q) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hR : c ≤ R) :
    Real.exp (2 * c * t) * E + 2 * c * Real.exp (2 * c * t) * Q =
        -2 * Real.exp (2 * c * t) * G + 2 * (c - R) * Real.exp (2 * c * t) * Q ∧
      Real.exp (2 * c * t) * E + 2 * c * Real.exp (2 * c * t) * Q ≤ 0 := by
  have heq : Real.exp (2 * c * t) * E + 2 * c * Real.exp (2 * c * t) * Q =
      -2 * Real.exp (2 * c * t) * G + 2 * (c - R) * Real.exp (2 * c * t) * Q := by
    rw [hE]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hp := (Real.exp_pos (2 * c * t)).le
  nlinarith [mul_nonneg hp hG, mul_nonneg (mul_nonneg hp hQ) (sub_nonneg.2 hR)]

/-- **Before positivity** (`#decay`). If only `R ≥ -d e^{-t}` with `d ≥ 0` is known, the
growth exponent is `∫₀ᵗ d e^{-s} ds = d (1 - e^{-t})`, and the growth factor
`exp (d (1 - e^{-t}))` stays below `e^d` for every `t`, because `e^{-t} ≥ 0` and `d ≥ 0`.
So `|A|` can grow by at most the fixed factor `e^d` (not decay). -/
theorem growth_before_positivity (d t : ℝ) (hd : 0 ≤ d) :
    ∫ s in (0 : ℝ)..t, d * Real.exp (-s) = d * (1 - Real.exp (-t)) ∧
      Real.exp (d * (1 - Real.exp (-t))) ≤ Real.exp d := by
  constructor
  · have hF : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s => -d * Real.exp (-s)) (d * Real.exp (-s)) s := by
      intro s _
      refine (((hasDerivAt_neg' s).exp).const_mul (-d)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun s : ℝ => d * Real.exp (-s)).intervalIntegrable _ _)]
    simp only [neg_zero, Real.exp_zero]
    ring
  · exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hd (Real.exp_pos (-t)).le])

/-- The derivative of `a e^{-cs}` is `-(a c) e^{-cs}`. -/
private lemma hasDerivAt_exp_tail (a c s : ℝ) :
    HasDerivAt (fun s => a * Real.exp (-c * s)) (-(a * c) * Real.exp (-c * s)) s := by
  refine ((((hasDerivAt_id' s).const_mul (-c)).exp).const_mul a).congr_deriv ?_
  ring

/-- **Integral of an exponential rate** (`#lengths`). For `c > 0` and `C₀ ≥ 0`,
`∫ₜᵘ C₀ e^{-cs} ds = (C₀/c)(e^{-ct} - e^{-cu}) ≤ (C₀/c) e^{-ct}`.
The equality uses `c ≠ 0`; the bound uses `C₀/c ≥ 0` and `e^{-cu} > 0`. -/
theorem integral_exp_decay (C₀ c t u : ℝ) (hc : 0 < c) (hC : 0 ≤ C₀) :
    ∫ s in t..u, C₀ * Real.exp (-c * s) =
        C₀ / c * (Real.exp (-c * t) - Real.exp (-c * u)) ∧
      C₀ / c * (Real.exp (-c * t) - Real.exp (-c * u)) ≤ C₀ / c * Real.exp (-c * t) := by
  have hKc : C₀ / c * c = C₀ := div_mul_cancel₀ C₀ hc.ne'
  constructor
  · have hF : ∀ s ∈ Set.uIcc t u, HasDerivAt (fun s => -(C₀ / c) * Real.exp (-c * s))
        (C₀ * Real.exp (-c * s)) s := fun s _ => by
      refine (hasDerivAt_exp_tail (-(C₀ / c)) c s).congr_deriv ?_
      rw [show -(-(C₀ / c) * c) = C₀ / c * c by ring, hKc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun s : ℝ => C₀ * Real.exp (-c * s)).intervalIntegrable _ _)]
    ring
  · have : 0 ≤ C₀ / c * Real.exp (-c * u) := by positivity
    linarith

/-- **Convergence of lengths** (`#moving`, `#lengths`). Let `L(s)` be the logarithm of a
length, with derivative `L'(s)` for `s ≥ 0`, and suppose the rate decays exponentially:
`|L'(s)| ≤ C₀ e^{-cs}` with `c > 0`. Then for `0 ≤ t ≤ u`,
`|L(u) - L(t)| ≤ (C₀/c) e^{-ct}`, uniformly in `u`, and hence `L(s)` converges as
`s → ∞`. Absolute integrability of the rate suffices, and square integrability alone does not
(`reciprocal_ellipse`). For a signed rate it is not necessary: `L(t) = sin t / (1 + t)`
converges although `∫₀^∞ |L'| = ∞`. -/
theorem log_length_cauchy (L L' : ℝ → ℝ) (C₀ c : ℝ) (hc : 0 < c)
    (hderiv : ∀ s, 0 ≤ s → HasDerivAt L (L' s) s)
    (hbound : ∀ s, 0 ≤ s → |L' s| ≤ C₀ * Real.exp (-c * s)) :
    (∀ t u, 0 ≤ t → t ≤ u → |L u - L t| ≤ C₀ / c * Real.exp (-c * t)) ∧
      ∃ ℓ, Tendsto L atTop (𝓝 ℓ) := by
  have hKc : C₀ / c * c = C₀ := div_mul_cancel₀ C₀ hc.ne'
  have hC₀ : 0 ≤ C₀ := by
    have := (abs_nonneg _).trans (hbound 0 le_rfl)
    simpa using this
  have hK0 : 0 ≤ C₀ / c := div_nonneg hC₀ hc.le
  -- `g σ s = L s + σ (C₀/c) e^{-cs}` has derivative `L' s - σ C₀ e^{-cs}` for `s ≥ 0`.
  have hg : ∀ σ s, 0 ≤ s → HasDerivAt (fun s => L s + σ * (C₀ / c) * Real.exp (-c * s))
      (L' s - σ * (C₀ * Real.exp (-c * s))) s := by
    intro σ s hs
    refine ((hderiv s hs).add (hasDerivAt_exp_tail (σ * (C₀ / c)) c s)).congr_deriv ?_
    rw [mul_assoc σ, hKc]
    ring
  have hcont : ∀ σ : ℝ,
      ContinuousOn (fun s => L s + σ * (C₀ / c) * Real.exp (-c * s)) (Set.Ici 0) :=
    fun σ s hs => (hg σ s hs).continuousAt.continuousWithinAt
  -- `L + (C₀/c) e^{-cs}` decreases and `L - (C₀/c) e^{-cs}` increases on `[0, ∞)`.
  have hanti : AntitoneOn (fun s => L s + 1 * (C₀ / c) * Real.exp (-c * s)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hcont 1) ?_ ?_ <;> rw [interior_Ici]
    · exact fun s hs => (hg 1 s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg 1 s (le_of_lt hs)).deriv]
      linarith [le_abs_self (L' s), hbound s (le_of_lt hs)]
  have hmono : MonotoneOn (fun s => L s + -1 * (C₀ / c) * Real.exp (-c * s)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcont (-1)) ?_ ?_ <;> rw [interior_Ici]
    · exact fun s hs => (hg (-1) s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg (-1) s (le_of_lt hs)).deriv]
      linarith [neg_abs_le (L' s), hbound s (le_of_lt hs)]
  have hcauchy : ∀ t u, 0 ≤ t → t ≤ u → |L u - L t| ≤ C₀ / c * Real.exp (-c * t) := by
    intro t u ht htu
    have hu : (0 : ℝ) ≤ u := ht.trans htu
    have h1 := hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 hu) htu
    have h2 := hmono (Set.mem_Ici.2 ht) (Set.mem_Ici.2 hu) htu
    have h3 : 0 ≤ C₀ / c * Real.exp (-c * u) := mul_nonneg hK0 (Real.exp_pos _).le
    simp only [one_mul, neg_one_mul] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hcauchy, cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)⟩
  have hlim : Tendsto (fun N : ℝ => C₀ / c * Real.exp (-c * N)) atTop (𝓝 (C₀ / c * 0)) := by
    refine Tendsto.const_mul (C₀ / c) ?_
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa [Function.comp_def, neg_mul] using this
  rw [mul_zero] at hlim
  obtain ⟨N, hN, hN0⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  refine ⟨N, fun (n : ℝ) (hn : N ≤ n) => ?_⟩
  rw [Real.dist_eq]
  exact (hcauchy N n hN0 hn).trans_lt hN

/-- The exponential rate `v₁(t) = ½ e^{-t}` of the first ellipse (`#ellipses`). -/
noncomputable def expRate (t : ℝ) : ℝ := (1 / 2) * Real.exp (-t)

/-- The reciprocal rate `v₂(t) = 1/(2(1 + t))` of the second ellipse (`#ellipses`). -/
noncomputable def recipRate (t : ℝ) : ℝ := 1 / (2 * (1 + t))

/-- The axis `a₁(t) = exp ((1 - e^{-t})/2)` of the first ellipse: `log a₁` has
derivative `v₁` and `a₁(0) = 1` (`#ellipses`). -/
noncomputable def expAxis (t : ℝ) : ℝ := Real.exp ((1 - Real.exp (-t)) / 2)

/-- The axis `a₂(t) = √(1 + t)` of the second ellipse: `log a₂` has derivative `v₂` for
`t ≥ 0` and `a₂(0) = 1` (`#ellipses`). -/
noncomputable def recipAxis (t : ℝ) : ℝ := Real.sqrt (1 + t)

/-- **The first ellipse** (`#ellipses`). The rate `v₁ = ½ e^{-t}` decays exponentially,
`∫₀^∞ v₁² = 1/8`, and the axis `a₁` with `a₁(0) = 1` and `(log a₁)' = v₁` converges to
`√e = exp (1/2)`. At `t = 3` the axis is `exp ((1 - e^{-3})/2) ≈ 1.61` (the decimal value
is not proved here). -/
theorem exponential_ellipse :
    expAxis 0 = 1 ∧ (∀ t, HasDerivAt (Real.log ∘ expAxis) (expRate t) t) ∧
      Tendsto expAxis atTop (𝓝 (Real.sqrt (Real.exp 1))) ∧
      ∫ t in Set.Ioi (0 : ℝ), expRate t ^ 2 = 1 / 8 := by
  have hlog : Real.log ∘ expAxis = fun t => (1 - Real.exp (-t)) / 2 := by
    funext t
    simp [expAxis]
  refine ⟨by simp [expAxis], fun t => ?_, ?_, ?_⟩
  · rw [hlog]
    refine ((((hasDerivAt_neg' t).exp).const_sub 1).div_const 2).congr_deriv ?_
    simp only [expRate]
    ring
  · have hin : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
      (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero).div_const 2
    rw [sub_zero] at hin
    rw [← Real.exp_half]
    exact (Real.continuous_exp.tendsto _).comp hin
  · have hg : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x => -(1 / 8) * Real.exp (-2 * x))
        (expRate x ^ 2) x := by
      intro x _
      have hsq : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      refine ((((hasDerivAt_id' x).const_mul (-2)).exp).const_mul (-(1 / 8 : ℝ))).congr_deriv ?_
      rw [hsq, expRate]
      ring
    have hlim : Tendsto (fun x : ℝ => -(1 / 8) * Real.exp (-2 * x)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul (-(1 / 8 : ℝ))
      simpa [Function.comp_def] using this
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg (fun x _ => sq_nonneg _) hlim]
    norm_num

/-- **The second ellipse** (`#ellipses`). The rate `v₂ = 1/(2(1 + t))` is square
integrable, `∫₀^∞ v₂² = 1/4`, but the axis `a₂ = √(1 + t)` with `a₂(0) = 1` and
`(log a₂)' = v₂` for `t ≥ 0` tends to infinity. At `t = 3` the axis is `2`. So a square
integrable rate does not force convergence. For this nonnegative rate, integrability of the
first power is necessary; for signed rates absolute integrability is sufficient but not
necessary. -/
theorem reciprocal_ellipse :
    recipAxis 0 = 1 ∧ (∀ t, 0 ≤ t → HasDerivAt (Real.log ∘ recipAxis) (recipRate t) t) ∧
      Tendsto recipAxis atTop atTop ∧
      ∫ t in Set.Ioi (0 : ℝ), recipRate t ^ 2 = 1 / 4 := by
  refine ⟨by simp [recipAxis], fun t ht => ?_, ?_, ?_⟩
  · have hpos : 0 < 1 + t := by linarith
    have hsq : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hd := ((Real.hasDerivAt_sqrt hpos.ne').comp t
      ((hasDerivAt_id' t).const_add 1)).log hsq
    refine hd.congr_deriv ?_
    have hss : Real.sqrt (1 + t) * Real.sqrt (1 + t) = 1 + t := Real.mul_self_sqrt hpos.le
    simp only [Function.comp_apply]
    rw [mul_one, div_div, mul_assoc, hss, recipRate]
  · exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  · have hg : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x => -(4 * (1 + x))⁻¹)
        (recipRate x ^ 2) x := by
      intro x hx
      have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.1 hx]
      refine ((((hasDerivAt_id' x).const_add 1).const_mul 4).inv
        (by positivity)).neg.congr_deriv ?_
      rw [recipRate]
      field_simp
      ring
    have hlim : Tendsto (fun x : ℝ => -(4 * (1 + x))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop
          (by norm_num : (0 : ℝ) < 4))).neg
      simpa [Function.comp_def] using this
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg (fun x _ => sq_nonneg _) hlim]
    norm_num

end RicciFlow.Geometry.SolitonErrorDecay
