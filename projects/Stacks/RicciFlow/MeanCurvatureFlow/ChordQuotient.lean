/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-! # The chord quotient tends to the second fundamental form

Source: Differential Geometry Stacks Project, Mean Curvature Flow, tangent-balls/test
(#moving, #result).

Let `F : E → V` be a map into a real inner product space, fix a point `x`, and let `n ∈ V` be
normal to the tangent space `range dF_x`. The *chord quotient* along the chord from `F x` to
`F y` is
`K(x, y) = 2 ⟨F x - F y, n⟩ / ‖F x - F y‖²`.
For a unit normal `n` and `F y ≠ F x`, the sphere centred at `F x - r n` through `F x` also
passes through `F y` exactly when `r K(x, y) = 1` (expand `‖F x - F y - r n‖² = r²`). So for
`K ≠ 0` the signed parameter is `r = 1 / K`, the centre is `F x - n / K`, and the radius is
`1 / |K|`; for `K = 0` there is no finite centre on the normal line.

The quotient has no single value on the diagonal `y = x`. Along a fixed direction `v` with
`dF_x v ≠ 0`, however, `y = x + s v` gives a limit as `s → 0` (from either side):
`K(x, x + s v) → -⟨D²F(x)(v, v), n⟩ / ‖dF_x v‖²`.
Since `n` is normal, `⟨D²F(x)(v, v), n⟩ = ⟨A(v, v), n⟩` for the second fundamental form `A`.

Proof. Second-order Taylor expansion along the line `t ↦ x + t v` gives
`F (x + s v) = F x + s dF_x v + (s²/2) D²F(x)(v, v) + ρ(s)` with `ρ(s) = o(s²)`.
Pairing with `n` kills the first-order term, so the numerator is
`-s² ⟨D²F(x)(v, v), n⟩ + o(s²)`, while the denominator is `s² ‖dF_x v‖² + o(s²)`.
Divide both by `s²`.

The sign: for the unit circle `F θ = (cos θ, sin θ)` at `θ = 0` with the outward normal
`n = F 0`, the limit is `1`; with the inward normal it is `-1`.

Main results: `chord_quotient_limit` (with derivatives `F'`, `F''` supplied as hypotheses, no
dimension assumption) and `chord_quotient_limit_secondFundamentalForm` (for `C²` maps from a
finite-dimensional space, in terms of `A` from `MeanCurvatureVector`).
-/

namespace RicciFlow.MeanCurvatureFlow.ChordQuotient

open Filter Asymptotics Topology RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

section General

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- Second-order Taylor expansion along a line, two-sided. If `F` has derivative `F' y` at every
`y` near `x` and `F'` has derivative `F''` at `x`, then the remainder
`ρ(t) = F (x + t v) - F x - t F' x v - (t²/2) F'' v v` is `o(t²)` as `t → 0`.
The first hypothesis gives the derivative of `ρ` near `0`; the second makes that derivative
`o(t)`; the mean value inequality then integrates `o(t)` to `o(t²)`. -/
theorem taylor_two_line {F : E → V} {F' : E → E →L[ℝ] V} {F'' : E →L[ℝ] E →L[ℝ] V} {x : E}
    (hF : ∀ᶠ y in 𝓝 x, HasFDerivAt F (F' y) y) (hF' : HasFDerivAt F' F'' x) (v : E) :
    (fun t : ℝ => F (x + t • v) - F x - t • F' x v - (t ^ 2 / 2) • F'' v v) =o[𝓝 0]
      fun t => t ^ 2 := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasFDerivAt F (F' (x + t • v)) (x + t • v) := by
    have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      have : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa using this.tendsto 0
    exact Metric.eventually_nhds_iff_ball.1 (hc.eventually hF)
  set R : ℝ → V := fun t => F (x + t • v) - t • F' x v - (t ^ 2 / 2) • F'' v v with hRdef
  have hR : ∀ t ∈ Metric.ball (0 : ℝ) ε, HasDerivWithinAt R
      (F' (x + t • v) v - F' x v - t • F'' v v) (Metric.ball 0 ε) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := (hball t ht).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => t • F' x v) (F' x v) t := by
      simpa using (hasDerivAt_id t).smul_const (F' x v)
    have h4 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • F'' v v) (t • F'' v v) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).smul_const (F'' v v)
      convert this using 2
      ring
    exact ((h2.sub h3).sub h4).hasDerivWithinAt
  have hR' : (fun t : ℝ => F' (x + t • v) v - F' x v - t • F'' v v)
      =o[𝓝[Metric.ball (0 : ℝ) ε] (0 : ℝ)] fun t => (t - 0) ^ 1 := by
    rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds 0 hε)]
    have hk : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => t • v) := by fun_prop
      simpa using this.tendsto 0
    have h0 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF').comp_tendsto hk
    have h5 : (fun t : ℝ => t • v) =O[𝓝 0] fun t => (t - 0) ^ 1 := by
      refine IsBigO.of_bound ‖v‖ (Eventually.of_forall fun t => ?_)
      simp [norm_smul, mul_comm]
    refine (((ContinuousLinearMap.apply ℝ V v).isBigO_comp _ _).trans_isLittleO
      (h0.trans_isBigO h5)).congr_left fun t => ?_
    simp
  have key := (convex_ball (0 : ℝ) ε).isLittleO_pow_succ_real (Metric.mem_ball_self hε) hR hR'
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds 0 hε)] at key
  refine key.congr (fun t => ?_) (fun t => by simp)
  simp only [hRdef]
  simp
  abel

/-- **The chord quotient limit.** Let `F` have derivative `F' y` at every `y` near `x`, and let
`F'` have derivative `F''` at `x` (so `F'' v v` is the second derivative `D²F(x)(v, v)`). Let
`v` be a direction with `F' x v ≠ 0`, and let `n` be orthogonal to the range of `F' x` (it need
not be a unit vector). Then the chord quotient
`K(s) = 2 ⟨F x - F (x + s v), n⟩ / ‖F x - F (x + s v)‖²`
tends to `-⟨F'' v v, n⟩ / ‖F' x v‖²` as `s → 0`, `s ≠ 0`.
Orthogonality of `n` removes the order-`s` term of the numerator; `F' x v ≠ 0` makes the
denominator of the limit nonzero. -/
theorem chord_quotient_limit {F : E → V} {F' : E → E →L[ℝ] V} {F'' : E →L[ℝ] E →L[ℝ] V}
    {x : E} (hF : ∀ᶠ y in 𝓝 x, HasFDerivAt F (F' y) y) (hF' : HasFDerivAt F' F'' x) {v : E}
    (hv : F' x v ≠ 0) {n : V} (hn : ∀ u : E, inner ℝ (F' x u) n = 0) :
    Tendsto (fun s : ℝ => 2 * inner ℝ (F x - F (x + s • v)) n / ‖F x - F (x + s • v)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (-inner ℝ (F'' v v) n / ‖F' x v‖ ^ 2)) := by
  -- `ρ` is the Taylor remainder and `σ = ρ / t²` tends to `0`.
  let ρ : ℝ → V := fun t => F (x + t • v) - F x - t • F' x v - (t ^ 2 / 2) • F'' v v
  have hσ : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • ρ t) (𝓝[≠] 0) (𝓝 0) :=
    ((taylor_two_line hF hF' v).mono nhdsWithin_le_nhds).tendsto_inv_smul_nhds_zero
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  -- After dividing numerator and denominator by `t²`, the quotient is continuous in `(t, σ)`.
  have hlim0 : Tendsto (fun t : ℝ => (-inner ℝ (F'' v v) n - 2 * inner ℝ ((t ^ 2)⁻¹ • ρ t) n) /
      ‖F' x v + (t / 2) • F'' v v + t • ((t ^ 2)⁻¹ • ρ t)‖ ^ 2) (𝓝[≠] 0)
      (𝓝 ((-inner ℝ (F'' v v) n - 2 * inner ℝ (0 : V) n) /
        ‖F' x v + ((0 : ℝ) / 2) • F'' v v + (0 : ℝ) • (0 : V)‖ ^ 2)) := by
    refine Tendsto.div ?_ ?_ ?_
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hσ.inner tendsto_const_nhds))
    · exact ((tendsto_const_nhds.add ((ht.div_const 2).smul tendsto_const_nhds)).add
        (ht.smul hσ)).norm.pow 2
    · simpa using hv
  have hlim : Tendsto (fun t : ℝ => (-inner ℝ (F'' v v) n - 2 * inner ℝ ((t ^ 2)⁻¹ • ρ t) n) /
      ‖F' x v + (t / 2) • F'' v v + t • ((t ^ 2)⁻¹ • ρ t)‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (-inner ℝ (F'' v v) n / ‖F' x v‖ ^ 2)) := by
    convert hlim0 using 2
    simp
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (htne : t ≠ 0)
  have hdiff : F x - F (x + t • v) =
      -(t • (F' x v + (t / 2) • F'' v v + t • ((t ^ 2)⁻¹ • ρ t))) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show t * t * (t ^ 2)⁻¹ = 1 by field_simp, one_smul, show t * (t / 2) = t ^ 2 / 2 by ring]
    simp only [ρ]
    abel
  have hnum : 2 * inner ℝ (-(t • (F' x v + (t / 2) • F'' v v + t • ((t ^ 2)⁻¹ • ρ t)))) n =
      t ^ 2 * (-inner ℝ (F'' v v) n - 2 * inner ℝ ((t ^ 2)⁻¹ • ρ t) n) := by
    rw [inner_neg_left, real_inner_smul_left, inner_add_left, inner_add_left, hn v,
      real_inner_smul_left, real_inner_smul_left]
    ring
  rw [hdiff, hnum, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_div_mul_left _ _ (pow_ne_zero 2 htne)]

end General

section Immersion

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The chord quotient limit, in terms of the second fundamental form.** Let `F` be `C²` at
`x`, let `v` be a direction with `dF_x v ≠ 0`, and let `n` be normal to the tangent space
`range dF_x`. Then `K(s) = 2 ⟨F x - F (x + s v), n⟩ / ‖F x - F (x + s v)‖²` tends to
`-⟨A(v, v), n⟩ / ‖dF_x v‖²` as `s → 0`, `s ≠ 0`, where `A(v, v)` is the normal part of
`D²F(x)(v, v)`. The `C²` hypothesis supplies the first and second derivatives; normality of `n`
both removes the order-`s` term and replaces `D²F(x)(v, v)` by `A(v, v)`. -/
theorem chord_quotient_limit_secondFundamentalForm {F : D → E} {x : D}
    (hF : ContDiffAt ℝ 2 F x) {v : D} (hv : fderiv ℝ F x v ≠ 0) {n : E}
    (hn : n ∈ (tangentSpace F x)ᗮ) :
    Tendsto (fun s : ℝ => 2 * inner ℝ (F x - F (x + s • v)) n / ‖F x - F (x + s • v)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (-inner ℝ (secondFundamentalForm F x v v) n / ‖fderiv ℝ F x v‖ ^ 2)) := by
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt F (fderiv ℝ F y) y :=
    (hF.eventually (by simp)).mono fun y hy => (hy.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ u : D, inner ℝ (fderiv ℝ F x u) n = 0 := fun u =>
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u) hn
  have h4 : inner ℝ (secondFundamentalForm F x v v) n =
      inner ℝ (fderiv ℝ (fderiv ℝ F) x v v) n := by
    rw [secondFundamentalForm, normalPart, inner_sub_left,
      Submodule.inner_right_of_mem_orthogonal ((tangentSpace F x).starProjection_apply_mem _) hn,
      sub_zero]
  rw [h4]
  exact chord_quotient_limit h1 h2 hv h3

end Immersion

end RicciFlow.MeanCurvatureFlow.ChordQuotient
