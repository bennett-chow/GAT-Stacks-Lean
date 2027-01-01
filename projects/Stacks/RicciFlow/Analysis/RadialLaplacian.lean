/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.LaplacianRules
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The flat Laplacian of a radial function

Let `E` be a finite-dimensional real inner product space of dimension `n = finrank ℝ E`, and let
`Δ` be Mathlib's Laplacian (the trace of the second derivative, so `Δ‖x‖² = 2n`; this is the
analyst's Laplacian, with nonpositive spectrum). For a point `x ≠ 0` write `r = ‖x‖`. If
`φ : ℝ → ℝ` is `C²` near `r`, the radial function `u(y) = φ(‖y‖)` satisfies

  `Δu(x) = φ″(r) + (n − 1) φ′(r) / r`.

Consequences at every `x ≠ 0`:

* `Δ‖x‖ = (n − 1)/‖x‖` and `Δ‖x‖² = 2n` (the latter also at `x = 0`);
* `Δ‖x‖^p = p (p + n − 2) ‖x‖^{p−2}` for every real exponent `p`;
* `Δ‖x‖^{2−n} = 0`: the Newtonian potential is harmonic off the origin (for `n ≥ 3` this is the
  Green function profile; for `n = 2` the power is the constant `1`, for `n = 1` it is `|x|`);
* `Δ log‖x‖ = (n − 2)/‖x‖²`, which vanishes exactly when `n = 2`.

Why the planar profile is a logarithm. Off the origin the radial formula reads
`Δu = r^{1−n} (r^{n−1} φ′)′`. So a radial harmonic function on `r > 0` has
`(r^{n−1} φ′)′ = 0`, hence `φ′ = C r^{1−n}`. For `n ≠ 2` this integrates to a multiple of
`r^{2−n}` plus a constant. For `n = 2` it integrates to `C log r` plus a constant, since then
`2 − n = 0` and the power `r^{2−n}` is constant. In the plane a power `‖x‖^p` is harmonic at a
point `x ≠ 0` exactly when `p = 0`, because `p (p + n − 2) = p²` there.

We prove the squared norm formula at every point. The general radial and power formulas here
assume `x ≠ 0`. Some powers extend smoothly across the origin. For singular Green profiles, a
distributional Laplacian also detects the source at zero: in the sense of distributions
`Δ‖x‖^{2−n} = −(n−2)|S^{n−1}| δ₀` for `n ≥ 3`, and `Δ log‖x‖ = 2π δ₀` for `n = 2`.
These distributional identities need their own argument and are not proved here.

Source: DG Stacks, geometric analysis, harmonic functions, *Green's function*
(`/threetheorems/geometric-analysis/harmonic-functions/green.html`).

Proof. The norm is smooth away from `0`, its gradient `x/‖x‖` has length `1`
(`norm_fderiv_norm`), and `‖x‖ = √(‖x‖²)` with `Δ‖x‖² = 2n` and `∇‖x‖² = 2x`, so the
square-root rule `laplacian_sqrt` gives `Δ‖x‖ = 2n/(2r) − 4r²/(4r³) = (n − 1)/r`. The chain rule
`laplacian_comp` then gives `Δ(φ ∘ ‖·‖) = φ′(r) (n − 1)/r + φ″(r) · 1`.
-/

open Filter Topology Laplacian

namespace RicciFlow.Analysis.RadialLaplacian

open RicciFlow.Analysis.LaplacianRules

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The length of a gradient equals the operator norm of the derivative:
`‖∇f(x)‖ = ‖Df(x)‖`, since `gradient` is the Riesz isometry applied to `fderiv`. -/
theorem norm_gradient_eq_norm_fderiv (f : E → ℝ) (x : E) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-- **Laplacian of the squared norm.** `Δ‖x‖² = 2n` at every `x`, where `n = finrank ℝ E`.
The second derivative of `‖·‖²` is the constant bilinear form `2⟪v, w⟫`, whose trace over an
orthonormal basis is `2n`. -/
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  let L : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have h1 : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = ⇑L := by
    funext y
    rw [fderiv_norm_sq_apply, ← ofNat_smul_eq_nsmul (R := ℝ)]
    rfl
  have hL (v : E) : fderiv ℝ (⇑L) x v v = 2 * ‖v‖ ^ 2 := by
    rw [ContinuousLinearMap.fderiv]
    change 2 * inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq]
  rw [laplacian_eq_sum_fderiv_fderiv b, h1]
  simp only [hL, b.orthonormal.1, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Laplacian of the norm.** For `x ≠ 0`, `Δ‖x‖ = (n − 1)/‖x‖` with `n = finrank ℝ E`.
The hypothesis `x ≠ 0` makes `‖x‖² > 0`, so that `‖·‖ = √(‖·‖²)` is smooth near `x` and the
square-root rule applies: `Δ‖x‖ = Δ‖x‖²/(2‖x‖) − ‖∇‖x‖²‖²/(4‖x‖³) = 2n/(2‖x‖) − 4‖x‖²/(4‖x‖³)`. -/
theorem laplacian_norm {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖) x = ((Module.finrank ℝ E : ℝ) - 1) / ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : 0 < ‖x‖ ^ 2 := by positivity
  have hq2 : ContDiffAt ℝ 2 (fun y : E => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have h := laplacian_sqrt (q := fun y : E => ‖y‖ ^ 2) hq hq2
  have hfun : (fun y : E => √(‖y‖ ^ 2)) = fun y : E => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  have hg : ‖gradient (fun y : E => ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
    rw [norm_gradient_eq_norm_fderiv, fderiv_norm_sq_apply, ← ofNat_smul_eq_nsmul (R := ℝ),
      norm_smul, innerSL_apply_norm]
    norm_num
  rw [hfun, laplacian_norm_sq, hg, Real.sqrt_sq hr.le] at h
  rw [h]
  field_simp
  ring

/-- **Laplacian of a radial function.** Let `x ≠ 0`, `r = ‖x‖`, and let `φ : ℝ → ℝ` be `C²` at
`r`. Then `Δ(φ(‖·‖))(x) = φ″(r) + (n − 1) φ′(r)/r`, with `n = finrank ℝ E`, `φ′ = deriv φ`
and `φ″ = deriv (deriv φ)`. The hypothesis `x ≠ 0` makes the norm smooth near `x`, with
gradient of length `1` and `Δ‖x‖ = (n − 1)/r` (`laplacian_norm`); the `C²` hypothesis on `φ`
feeds the chain rule `laplacian_comp`. -/
theorem laplacian_radial {φ : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖) :
    Δ (fun y : E => φ ‖y‖) x =
      deriv (deriv φ) ‖x‖ + ((Module.finrank ℝ E : ℝ) - 1) * deriv φ ‖x‖ / ‖x‖ := by
  have : Nontrivial E := nontrivial_of_ne x 0 hx
  have hn : ContDiffAt ℝ 2 (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
  have h := laplacian_comp (φ := φ) (f := fun y : E => ‖y‖) hφ hn
  have hg : ‖gradient (fun y : E => ‖y‖) x‖ = 1 := by
    rw [norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_norm (hn.differentiableAt (by norm_num))
  rw [laplacian_norm hx, hg] at h
  change Δ (φ ∘ fun y : E => ‖y‖) x = _
  rw [h]
  ring

/-- **Laplacian of a power of the norm.** For every real `p` and `x ≠ 0`,
`Δ‖x‖^p = p (p + n − 2) ‖x‖^{p−2}` with `n = finrank ℝ E` (real powers `Real.rpow`).
This is `laplacian_radial` with `φ(t) = t^p`, `φ′ = p t^{p−1}`, `φ″ = p (p − 1) t^{p−2}`:
`p(p − 1) r^{p−2} + (n − 1) p r^{p−1}/r = p(p + n − 2) r^{p−2}`. The hypothesis `x ≠ 0` gives
`r > 0`, where `t ↦ t^p` is smooth. -/
theorem laplacian_norm_rpow (p : ℝ) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖ ^ p) x =
      p * (p + (Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (p - 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hφ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ p) ‖x‖ :=
    Real.contDiffAt_rpow_const_of_ne hr.ne'
  simp only [laplacian_radial hx hφ, Real.deriv_rpow_const', deriv_const_mul_field']
  rw [show p - 1 - 1 = p - 2 by ring, show p - 1 = p - 2 + 1 by ring,
    Real.rpow_add_one hr.ne']
  field_simp
  ring

/-- **The Newtonian potential is harmonic off the origin.** For `x ≠ 0`,
`Δ‖x‖^{2−n} = 0` with `n = finrank ℝ E`: the exponent `p = 2 − n` is a root of
`p (p + n − 2)` in `laplacian_norm_rpow`, the other root being `p = 0`. The two roots coincide
when `n = 2`. For `n ≥ 3` this is the profile of the Green function of `ℝⁿ`. For `n = 2` it is
the constant `1`, and the Green profile is `log‖x‖` instead
(`laplacian_log_norm_of_finrank_eq_two`). For `n = 1` it is `|x|`. -/
theorem laplacian_norm_rpow_two_sub_finrank {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ))) x = 0 := by
  rw [laplacian_norm_rpow _ hx]
  ring

/-- **Laplacian of the logarithm of the norm.** For `x ≠ 0`,
`Δ log‖x‖ = (n − 2)/‖x‖²` with `n = finrank ℝ E`. This is `laplacian_radial` with
`φ = log`, `φ′(t) = 1/t`, `φ″(t) = −1/t²`: `−1/r² + (n − 1)/r²`. The hypothesis `x ≠ 0`
puts `‖x‖` in the domain `t ≠ 0` where `log` is smooth. -/
theorem laplacian_log_norm {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => Real.log ‖y‖) x = ((Module.finrank ℝ E : ℝ) - 2) / ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hφ : ContDiffAt ℝ 2 Real.log ‖x‖ := Real.contDiffAt_log.mpr hr.ne'
  rw [laplacian_radial hx hφ, Real.deriv_log', deriv_inv]
  field_simp
  ring

/-- **The logarithmic potential is harmonic off the origin in dimension two.** If
`finrank ℝ E = 2` and `x ≠ 0`, then `Δ log‖x‖ = 0`; this is `laplacian_log_norm` with
`n − 2 = 0`. In other dimensions `Δ log‖x‖ = (n − 2)/‖x‖² ≠ 0`. -/
theorem laplacian_log_norm_of_finrank_eq_two {x : E} (hE : Module.finrank ℝ E = 2)
    (hx : x ≠ 0) : Δ (fun y : E => Real.log ‖y‖) x = 0 := by
  rw [laplacian_log_norm hx, hE]
  norm_num

end RicciFlow.Analysis.RadialLaplacian
