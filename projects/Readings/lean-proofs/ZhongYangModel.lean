/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The sine model in the sharp Zhong–Yang eigenvalue bound

Source: Geometry and Topology Stacks Project, Geometric Analysis, *Harmonic Functions,
Eigenvalues and Heat*, page `harmonic-functions/sharp.html` (sections on the quotient,
moving the endpoints apart and together, and the finish).

**Theorem (Zhong–Yang).** On a closed connected Riemannian manifold with `Ric ≥ 0` and
diameter `D`, the first positive eigenvalue satisfies `λ₁ ≥ π² / D²`.

The page compares the rise `u(y) - u(x)` of an eigenfunction `-Δu = λu` with the rise of the
model wave `φ(r) = sin(ω(r + h)/2)`, where `0 < ω < π/D` and `h > 0` is chosen so that
`ω(D + h) < π`. The geometric reduction (the maximizing pair, second variation of energy,
Ricci curvature) stays in the text. This file checks the one-variable facts it uses:

* `zhong_yang_sine_model`: `φ' = (ω/2) cos(ω(r+h)/2)`, `4φ'' = -ω²φ`, and `φ > 0`, `φ' > 0`
  on the open interval `(-h, π/ω - h)`, which contains `[0, D]`; so `φ` is strictly increasing
  on an interval slightly larger than `[0, D]`.
* `rise_identity`: `sin(ω(m + r/2)) - sin(ω(m - r/2)) = 2 cos(ωm) sin(ωr/2)`.
* `hasDerivAt_comp_second`: the chain rule
  `(φ ∘ L)''(s₀) = φ''(L s₀) L'(s₀)² + φ'(L s₀) L''(s₀)`.
* `longitudinal_second_deriv`: for `L(s) = r + 2s`, the second derivative of `C φ(L(s))` at
  `0` is `4Cφ''(r) = -ω² A` with `A = Cφ(r)`.
* `transverse_length_derivs`: if `L² = r q` near `0`, `L(0) = r > 0` and `q'(0) = 0`, then
  `L'(0) = 0` and `2L''(0) = q''(0)`.
* `omega_sq_le_of_two_point`: from `-λA = (longitudinal) + (transverse)`, the bounds
  `longitudinal ≤ -ω²A`, `transverse ≤ 0` and `A > 0`, we get `λ ≥ ω²`.
* `exists_shift_of_lt_pi_div` and `pi_sq_div_sq_le_of_forall_omega`: the choice of `h` and
  the limit `ω ↑ π/D`, giving `λ ≥ π²/D²`.
* `circle_cos_eigenfunction`: on a circle of circumference `2D`, `cos(πs/D)` is `2D`-periodic
  and satisfies `u'' = -(π²/D²) u`, so the bound is sharp.
-/

namespace RicciFlow.Analysis.ZhongYangModel

/-- **The model wave.** Fix an angular frequency `ω > 0` and a shift `h > 0` with
`ω(D + h) < π`, and put `φ(r) = sin(ω(r + h)/2)`.

1. For every real `r`, `φ'(r) = (ω/2) cos(ω(r+h)/2)` and `φ''(r) = -(ω²/4) φ(r)`, that is
   `4φ'' = -ω²φ`. The factor `1/4` comes from the half distance in the phase.
2. On the open interval `(-h, π/ω - h)` the phase `ω(r+h)/2` lies in `(0, π/2)`, so `φ > 0`
   and `φ' > 0` there. Here `ω > 0` is used.
3. That interval contains `[0, D]`: the left end uses `h > 0`, the right end `ω(D + h) < π`.
4. `φ` is strictly increasing on that interval, slightly larger than `[0, D]`. -/
theorem zhong_yang_sine_model {ω h D : ℝ} (hω : 0 < ω) (hh : 0 < h)
    (hπ : ω * (D + h) < Real.pi) :
    (∀ r : ℝ,
      HasDerivAt (fun r => Real.sin (ω * (r + h) / 2)) (ω / 2 * Real.cos (ω * (r + h) / 2)) r ∧
      HasDerivAt (fun r => ω / 2 * Real.cos (ω * (r + h) / 2))
        (-(ω ^ 2 / 4) * Real.sin (ω * (r + h) / 2)) r) ∧
    (∀ r ∈ Set.Ioo (-h) (Real.pi / ω - h),
      0 < Real.sin (ω * (r + h) / 2) ∧ 0 < ω / 2 * Real.cos (ω * (r + h) / 2)) ∧
    Set.Icc 0 D ⊆ Set.Ioo (-h) (Real.pi / ω - h) ∧
    StrictMonoOn (fun r => Real.sin (ω * (r + h) / 2)) (Set.Ioo (-h) (Real.pi / ω - h)) := by
  have hin : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ω * (r + h) / 2) (ω / 2) r := by
    intro r
    convert ((hasDerivAt_id' r).add_const h).const_mul ω |>.div_const 2 using 1
    ring
  -- On `(-h, π/ω - h)` the phase `ω(r+h)/2` lies in `(0, π/2)`.
  have hphase : ∀ r ∈ Set.Ioo (-h) (Real.pi / ω - h),
      0 < ω * (r + h) / 2 ∧ ω * (r + h) / 2 < Real.pi / 2 := by
    intro r hr
    have h1 : 0 < r + h := by linarith [hr.1]
    have h2 : (r + h) * ω < Real.pi := (lt_div_iff₀ hω).1 (by linarith [hr.2])
    constructor
    · positivity
    · linarith
  refine ⟨fun r => ⟨?_, ?_⟩, fun r hr => ⟨?_, ?_⟩, ?_, ?_⟩
  · convert (hin r).sin using 1
    ring
  · convert (hin r).cos.const_mul (ω / 2) using 1
    ring
  · obtain ⟨h1, h2⟩ := hphase r hr
    exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  · obtain ⟨h1, h2⟩ := hphase r hr
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
    positivity
  · intro r hr
    refine ⟨by linarith [hr.1], ?_⟩
    have h2 : (r + h) * ω < Real.pi := by nlinarith [hr.2]
    have := (lt_div_iff₀ hω).2 h2
    linarith
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := hphase a ha
    obtain ⟨hb1, hb2⟩ := hphase b hb
    refine Real.strictMonoOn_sin ⟨?_, ha2.le⟩ ⟨?_, hb2.le⟩ ?_
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · change ω * (a + h) / 2 < ω * (b + h) / 2
      have : ω * a < ω * b := mul_lt_mul_of_pos_left hab hω
      linarith

/-- **Rise of a sine wave.** For two points at distance `r` with midpoint `m`,
`sin(ω(m + r/2)) - sin(ω(m - r/2)) = 2 cos(ωm) sin(ωr/2)`. For `0 < ωr < π` the factor
`2 sin(ωr/2)` is positive, so `cos(ωm) = 1` gives the greatest rise and `cos(ωm) = -1` the
greatest drop (for example `m = π/ω` gives a strictly negative rise). Both maximize the absolute
change across the steepest part of the wave, which suggests dividing by `sin(ωr/2)`. -/
theorem rise_identity (ω m r : ℝ) :
    Real.sin (ω * (m + r / 2)) - Real.sin (ω * (m - r / 2)) =
      2 * Real.cos (ω * m) * Real.sin (ω * r / 2) := by
  have h1 : (ω * (m + r / 2) - ω * (m - r / 2)) / 2 = ω * r / 2 := by ring
  have h2 : (ω * (m + r / 2) + ω * (m - r / 2)) / 2 = ω * m := by ring
  rw [Real.sin_sub_sin, h1, h2]
  ring

/-- **Second-order chain rule.** Suppose `f` has derivative `f'` near `L(s₀)`, and `f'` has
derivative `f''` at `L(s₀)`; suppose `L` has derivative `L'` near `s₀`, and `L'` has derivative
`l''` at `s₀`. Then `f ∘ L` has derivative `f'(L s) L'(s)` near `s₀`, and that derivative has
derivative `f'' L'(s₀)² + f'(L s₀) l''` at `s₀`:
`(f ∘ L)''(s₀) = f''(L s₀) L'(s₀)² + f'(L s₀) L''(s₀)`.
On the page `f = Cφ` and `L` is a smooth upper bound for the distance between moving
endpoints. Longitudinal motion has `L'(0)² = 4`; parallel transverse motion has `L'(0) = 0`. -/
theorem hasDerivAt_comp_second {f f' L L' : ℝ → ℝ} {s₀ f'' l'' : ℝ}
    (hf : ∀ᶠ x in nhds (L s₀), HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f'' (L s₀))
    (hL : ∀ᶠ s in nhds s₀, HasDerivAt L (L' s) s) (hL' : HasDerivAt L' l'' s₀) :
    (∀ᶠ s in nhds s₀, HasDerivAt (fun s => f (L s)) (f' (L s) * L' s) s) ∧
    HasDerivAt (fun s => f' (L s) * L' s) (f'' * L' s₀ ^ 2 + f' (L s₀) * l'') s₀ := by
  have hLc : ContinuousAt L s₀ := hL.self_of_nhds.continuousAt
  have hfL : ∀ᶠ s in nhds s₀, HasDerivAt f (f' (L s)) (L s) := hLc.tendsto.eventually hf
  refine ⟨(hfL.and hL).mono fun s hs => hs.1.comp s hs.2, ?_⟩
  have h1 : HasDerivAt (fun s => f' (L s)) (f'' * L' s₀) s₀ := hf'.comp s₀ hL.self_of_nhds
  convert h1.mul hL' using 1
  ring

/-- **Moving the endpoints apart.** With `L(s) = r + 2s` (each endpoint moves at unit speed
in opposite directions), the comparison function `s ↦ Cφ(L(s))`, `φ(r) = sin(ω(r + h)/2)`,
has first derivative `2Cφ'(r + 2s)` and second derivative at `0` equal to
`4Cφ''(r) = -ω² A`, where `A = Cφ(r)`. The factor `4 = L'(0)²` cancels the `1/4` in `φ''`. -/
theorem longitudinal_second_deriv (ω h r C : ℝ) :
    (∀ s : ℝ, HasDerivAt (fun s => C * Real.sin (ω * (r + 2 * s + h) / 2))
      (C * (ω / 2 * Real.cos (ω * (r + 2 * s + h) / 2)) * 2) s) ∧
    HasDerivAt (fun s => C * (ω / 2 * Real.cos (ω * (r + 2 * s + h) / 2)) * 2)
      (-ω ^ 2 * (C * Real.sin (ω * (r + h) / 2))) 0 := by
  have hin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ω * (r + 2 * s + h) / 2) ω s := by
    intro s
    convert ((((hasDerivAt_id' s).const_mul 2).const_add r).add_const h).const_mul ω
      |>.div_const 2 using 1
    ring
  refine ⟨fun s => ?_, ?_⟩
  · convert (hin s).sin.const_mul C using 1
    ring
  · have harg : ω * (r + 2 * 0 + h) / 2 = ω * (r + h) / 2 := by ring
    convert (((hin 0).cos.const_mul (ω / 2)).const_mul C).mul_const 2 using 1
    rw [harg]
    ring

/-- **The transverse length bound.** Suppose `L(s)² = r q(s)` near `s = 0`, with `L(0) = r > 0`,
where `q` is the path energy of the translated geodesic and `q'(0) = 0`. If `L` and `q` have
derivatives `L'`, `q'` near `0`, and `L'`, `q'` have derivatives `l''`, `q''` at `0`, then
`L'(0) = 0` and `2 L''(0) = q''(0)`. The page writes the second identity as
`2r L''(0) = r q''(0)`; we cancel `r` using `r > 0`. -/
theorem transverse_length_derivs {L L' q q' : ℝ → ℝ} {r l'' q'' : ℝ} (hr : 0 < r)
    (hLq : ∀ᶠ s in nhds 0, L s ^ 2 = r * q s) (hL0 : L 0 = r)
    (hL : ∀ᶠ s in nhds 0, HasDerivAt L (L' s) s) (hL' : HasDerivAt L' l'' 0)
    (hq : ∀ᶠ s in nhds 0, HasDerivAt q (q' s) s) (hq0 : q' 0 = 0) (hq' : HasDerivAt q' q'' 0) :
    L' 0 = 0 ∧ 2 * l'' = q'' := by
  -- Differentiate `L² = r q` at every point near `0`.
  have hev : ∀ᶠ s in nhds (0 : ℝ), 2 * L s * L' s = r * q' s := by
    filter_upwards [hLq.eventually_nhds, hL, hq] with s hs hLs hqs
    have d1 : HasDerivAt (fun t => L t ^ 2) (2 * L s * L' s) s := by
      convert hLs.fun_pow 2 using 1
      simp
    have d1' : HasDerivAt (fun t => r * q t) (2 * L s * L' s) s :=
      d1.congr_of_eventuallyEq (hs.mono fun t ht => ht.symm)
    exact d1'.unique (hqs.const_mul r)
  have hL'0 : L' 0 = 0 := by
    have h0 := hev.self_of_nhds
    rw [hL0, hq0] at h0
    have : r * L' 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  refine ⟨hL'0, ?_⟩
  -- Differentiate `2 L L' = r q'` once more at `0`.
  have g1 : HasDerivAt (fun s => 2 * L s * L' s) (2 * L' 0 * L' 0 + 2 * L 0 * l'') 0 := by
    convert (hL.self_of_nhds.const_mul 2).mul hL' using 1
  have g2 : HasDerivAt (fun s => 2 * L s * L' s) (r * q'') 0 :=
    (hq'.const_mul r).congr_of_eventuallyEq hev
  have key := g1.unique g2
  rw [hL'0, hL0] at key
  have : r * (2 * l'') = r * q'' := by linarith
  exact mul_left_cancel₀ hr.ne' this

/-- **Adding the two motions.** Let `A > 0` be the rise at the maximizing pair. If
`-λA = long + trans`, where the longitudinal Hessian difference satisfies `long ≤ -ω²A` and the
transverse sum satisfies `trans ≤ 0` (this uses `Ric ≥ 0`), then `λ ≥ ω²`. The positivity of
`A` is what allows the division. -/
theorem omega_sq_le_of_two_point {lam ω A long trans : ℝ} (hA : 0 < A)
    (hlong : long ≤ -ω ^ 2 * A) (htrans : trans ≤ 0) (hsum : -lam * A = long + trans) :
    ω ^ 2 ≤ lam := by
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) hA]

/-- **Choosing the shift.** If `0 < ω < π/D` with `D > 0`, there is `h > 0` with
`ω(D + h) < π`. One may take `h = (π - ωD)/(2ω)`. -/
theorem exists_shift_of_lt_pi_div {ω D : ℝ} (hω : 0 < ω) (hD : 0 < D)
    (hωD : ω < Real.pi / D) : ∃ h > 0, ω * (D + h) < Real.pi := by
  have hωD' : ω * D < Real.pi := by
    have := (lt_div_iff₀ hD).1 hωD
    linarith
  refine ⟨(Real.pi - ω * D) / (2 * ω), div_pos (by linarith) (by positivity), ?_⟩
  have : ω * (D + (Real.pi - ω * D) / (2 * ω)) = ω * D + (Real.pi - ω * D) / 2 := by
    field_simp
  rw [this]
  linarith

/-- **The limit `ω ↑ π/D`.** If `λ ≥ ω²` for every `ω` with `0 < ω < π/D`, where `D > 0`, then
`λ ≥ π²/D²`. Without `D > 0` the hypothesis can be vacuous. -/
theorem pi_sq_div_sq_le_of_forall_omega {lam D : ℝ} (hD : 0 < D)
    (hlam : ∀ ω : ℝ, 0 < ω → ω < Real.pi / D → ω ^ 2 ≤ lam) :
    Real.pi ^ 2 / D ^ 2 ≤ lam := by
  by_contra hlt
  push Not at hlt
  have hpD : 0 < Real.pi / D := div_pos Real.pi_pos hD
  have hsq : Real.sqrt lam < Real.pi / D := by
    rw [Real.sqrt_lt' hpD, div_pow]
    exact hlt
  have h0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  have hω := hlam ((Real.sqrt lam + Real.pi / D) / 2) (by linarith) (by linarith)
  have hgt : lam < ((Real.sqrt lam + Real.pi / D) / 2) ^ 2 := by
    rcases le_or_gt 0 lam with hl | hl
    · have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl
      nlinarith
    · nlinarith
  linarith

/-- **Sharpness on the circle.** On a circle of circumference `2D` (diameter `D > 0`) with
arclength `s`, the function `u(s) = cos(πs/D)` is `2D`-periodic and satisfies
`u'' = -(π²/D²) u`, i.e. `-Δu = λu` with `λ = π²/D²`. -/
theorem circle_cos_eigenfunction {D : ℝ} (hD : 0 < D) :
    (∀ s : ℝ,
      HasDerivAt (fun s => Real.cos (Real.pi * s / D))
        (-(Real.pi / D) * Real.sin (Real.pi * s / D)) s ∧
      HasDerivAt (fun s => -(Real.pi / D) * Real.sin (Real.pi * s / D))
        (-(Real.pi ^ 2 / D ^ 2) * Real.cos (Real.pi * s / D)) s) ∧
    Function.Periodic (fun s => Real.cos (Real.pi * s / D)) (2 * D) := by
  have hin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.pi * s / D) (Real.pi / D) s := by
    intro s
    convert ((hasDerivAt_id' s).const_mul Real.pi).div_const D using 1
    ring
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · convert (hin s).cos using 1
    ring
  · convert (hin s).sin.const_mul (-(Real.pi / D)) using 1
    ring
  · intro s
    have : Real.pi * (s + 2 * D) / D = Real.pi * s / D + 2 * Real.pi := by
      field_simp
    simp only
    rw [this, Real.cos_add_two_pi]

end RicciFlow.Analysis.ZhongYangModel
