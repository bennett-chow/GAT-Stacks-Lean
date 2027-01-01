/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PrimeNoAntecedents

/-! # Theorem 15.69, convergence at a finite endpoint (`hEnd`), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
l.5581), proof paragraph "Next, suppose that `Δ ≥ 3`" (l.5722–5725): "As before, using
Theorem 15.45, we obtain that `γ` is defined on all of `ℝ`", referring to Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5512–5523) in the proof of Theorem 15.60.

The node is `Thm1569EndpointLimitStatement'` (`Thm1569PrimeNoAntecedents.lean`): a flow line `γ`
of `∂_𝔱 - ∇f` on an open interval `J ⊊ (-∞, 0)`, along which `σ ↦ 𝒩_{γ σ}(a|σ|)` is constant
for every `a > 0`, converges in `ℛ` at every finite endpoint `σ* < 0` of `J`.

## The glue (proved here, `thm1569EndpointLimit'_of_children`)

1. **Entropy floor** (`thm1569EndpointFloor`). Fix `σ₀ ∈ J`; `γ σ₀ ∈ ℛ`, `𝔱(γ σ₀) = σ₀ < 0`.
   For `ε > 0`, Theorem 15.45(c) on the limit (`Thm1560SmallScaleNashStatement`) gives
   `r ∈ (0, 1]` with `𝒩_{γ σ₀}(r²) ≥ -ε`. With `a := r²/|σ₀|` the constancy hypothesis gives
   `𝒩_{γ σ}(a|σ|) = 𝒩_{γ σ₀}(r²) ≥ -ε` for every `σ ∈ J`.
2. **Side of the endpoint** (`ordConnected_endpoint_side`). As `J` is order connected and
   `σ* ∉ J`, either `σ* < J` (left endpoint) or `J < σ*` (right endpoint).
3. The two endpoint children (floor form) give the limit.

## Children

* `Thm1560SmallScaleNashStatement` (reused verbatim, `Thm1560WorldlineProof.lean:368`):
  Theorem 15.45(c) on the limit, `𝒩_x(r²) → 0` at regular `x`.
* `Thm1569EndpointLimitLeftStatement'`: the left endpoint (backward in time) in floor form.
* `Thm1569EndpointLimitRightStatement'`: the right endpoint (forward in time) in floor form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The endpoint children, floor form -/

variable (E) in
/-- **Child (left endpoint, floor form).** In the setting of `Thm1569EndpointLimitStatement'`,
let `γ` be a flow line of `∂_𝔱 - ∇f` on an open interval `J ⊆ (-∞, 0)` with a uniform entropy
floor: for every `ε > 0` some `a > 0` has `𝒩_{γ σ}(a|σ|) ≥ -ε` for all `σ ∈ J`. If `σ* < 0` is
the left endpoint of `J` (`σ* ∈ closure J`, `σ* < J`), then `γ σ → y ∈ ℛ`, `𝔱(y) = σ*`, as
`σ ↘ σ*`.

*Why true* (Bamler III, l.5725 with l.5521–5523). Take `ε = ε₀` of 15.45(b)'
(`Thm1545bStatement'`), applied on a far-tail window (`limitRowWindowNashSupportRow'`; the null
condition holds at `Δ ≥ 3`, Theorem 15.28(b)): `γ σ ∈ ℛ*` and `r̃(γ σ) ≥ ε₀ √(a|σ|)`, a uniform
scale `ρ > 0` for `σ` near `σ*`. The backward half of `Lem_tdrrm` (a),(g) (no forward survival,
so no `T*`-loss) makes `P(γ σ; ρ, -ρ²)` unscathed with `|Rm| ≤ ρ⁻²`. Along `γ`,
`d/dσ f(γ σ) = ∂_𝔱 f - |∇f|² = 0` by (15.70) (the trace gives `∂_𝔱 f = |∇f|²`), and
`τ(R + |∇f|²) = f - W` by (15.70) again, so `|∇f|` is bounded near `σ*`. For `σ₁ - σ*` small
the curve `γ` stays in the unscathed ball as `σ ↘ σ*` and is Cauchy there; the limit lies in
`ℛ_{σ*}`. Only the scalar/trace lines of (15.70) are used, not the tensor line. -/
def Thm1569EndpointLimitLeftStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ σ ∈ J,
            -ε ≤ limitPointedNash R.flow n (γ σ) (a * -σ)) →
          ∀ σs ∈ closure J, σs < 0 → (∀ σ ∈ J, σs < σ) →
            ∃ y ∈ R.flow.regularPart, (y.time : ℝ) = σs ∧ Tendsto γ (𝓝[J] σs) (𝓝 y)

variable (E) in
/-- **Child (right endpoint, floor form).** As `Thm1569EndpointLimitLeftStatement'`, but `σ* < 0`
is the right endpoint of `J` (`J < σ*`): `γ σ → y ∈ ℛ`, `𝔱(y) = σ*`, as `σ ↗ σ*`.

*Why true* (Bamler III, l.5725 with Claim 15.65, l.5512–5523). As for the left endpoint, the
floor at `ε₀` gives `r̃(γ σ) ≥ ρ > 0` near `σ*` and `|∇f|` is bounded along `γ` there. Going
forward in time, `Lem_tdrrm` (g) makes `P(γ σ; ρ, T*)` unscathed only for some
`T* ∈ (0, ρ²]`: if `T* ≥ σ* - σ` plus a margin the argument of the left endpoint applies.
Otherwise the worldlines of the ball die at `σ + T* < 0` with `K(x''; ·) → 0` for all later
`x''`; the translation identity (15.71) along local flow lines of `∂_𝔱 - ∇f` through `x''`
(`thm1569LocalFlowLine`) and the strong maximum principle (`ν_{x''; s}` has full support) rule
this out, as in l.5515–5519. This child carries the forward (`T*`) part of `Lem_tdrrm` (g); by
the J582 ruling it must be re-proved from non-guarded lemmas (death clause
`thm1560SlabRadiusDeath` is admissible), not cited from the `(g)`-type statements. -/
def Thm1569EndpointLimitRightStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ σ ∈ J,
            -ε ≤ limitPointedNash R.flow n (γ σ) (a * -σ)) →
          ∀ σs ∈ closure J, σs < 0 → (∀ σ ∈ J, σ < σs) →
            ∃ y ∈ R.flow.regularPart, (y.time : ℝ) = σs ∧ Tendsto γ (𝓝[J] σs) (𝓝 y)

/-! ## The glue -/

/-- A point outside an order-connected set lies below all of it or above all of it. -/
theorem ordConnected_endpoint_side {J : Set ℝ} (hJc : J.OrdConnected) {σs : ℝ} (hnot : σs ∉ J) :
    (∀ σ ∈ J, σs < σ) ∨ (∀ σ ∈ J, σ < σs) := by
  by_contra h
  push Not at h
  obtain ⟨⟨σ₁, h₁, h₁'⟩, ⟨σ₂, h₂, h₂'⟩⟩ := h
  exact hnot (hJc.out h₁ h₂ ⟨h₁', h₂'⟩)

/-- **The entropy floor from constancy and Theorem 15.45(c).** If `σ ↦ 𝒩_{γ σ}(a|σ|)` is
constant on `J ∋ σ₀` for every `a > 0`, and at `γ σ₀` every `ε > 0` has a scale `r > 0` with
`𝒩_{γ σ₀}(r²) ≥ -ε`, then every `ε > 0` has `a > 0` with `𝒩_{γ σ}(a|σ|) ≥ -ε` on `J`. -/
theorem thm1569EndpointFloor {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ} {J : Set ℝ}
    {γ : ℝ → F.SpaceTime} {σ₀ : ℝ} (hσ₀ : σ₀ ∈ J) (hneg : σ₀ < 0)
    (hconst : ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
      limitPointedNash F n (γ σ₁) (a * -σ₁) = limitPointedNash F n (γ σ₂) (a * -σ₂))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ -ε ≤ limitPointedNash F n (γ σ₀) (r ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ σ ∈ J, -ε ≤ limitPointedNash F n (γ σ) (a * -σ) := by
  obtain ⟨r, hr, hN⟩ := hsmall ε hε
  have hσ0 : 0 < -σ₀ := neg_pos.2 hneg
  refine ⟨r ^ 2 / -σ₀, div_pos (pow_pos hr 2) hσ0, fun σ hσ => ?_⟩
  have hscale : r ^ 2 / -σ₀ * -σ₀ = r ^ 2 := div_mul_cancel₀ _ hσ0.ne'
  rw [hconst _ (div_pos (pow_pos hr 2) hσ0) σ hσ σ₀ hσ₀, hscale]
  exact hN

/-- **`hEnd` (`Thm1569EndpointLimitStatement'`) over its children**: Theorem 15.45(c) on the
limit (`Thm1560SmallScaleNashStatement`) and the left and right endpoint limits in floor form.
The binder `NashTransferCoreStatement'` of the node is not needed by this glue. -/
theorem thm1569EndpointLimit'_of_children {n Δ : ℕ}
    (hc : Thm1560SmallScaleNashStatement.{u} E n Δ)
    (hL : Thm1569EndpointLimitLeftStatement'.{u} E n Δ)
    (hR : Thm1569EndpointLimitRightStatement'.{u} E n Δ) :
    Thm1569EndpointLimitStatement'.{u} E n Δ := by
  intro _ h1545 hn hΔ h3 _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJne hJs
    _ hfl hconst σs hcl hnot hneg
  obtain ⟨σ₀, hσ₀⟩ := hJne
  obtain ⟨ht₀, hreg₀, -⟩ := hfl σ₀ hσ₀
  have hσ₀neg : σ₀ < 0 := hJs hσ₀
  have hfloor := thm1569EndpointFloor hσ₀ hσ₀neg hconst (fun ε hε => by
    obtain ⟨r, hr, -, hN⟩ := hc hn hΔ h3 Y Z hlim φ R C hZ (γ σ₀) hreg₀
      (by rw [ht₀]; exact hσ₀neg) ε hε
    exact ⟨r, hr, hN⟩)
  rcases ordConnected_endpoint_side hJc hnot with hside | hside
  · exact hL h1545 hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
      hfloor σs hcl hneg hside
  · exact hR h1545 hn hΔ h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
      hfloor σs hcl hneg hside

/-- **`hEnd` in the shape of the box 2.18 binder** (`ℝⁿ`, `Δ = 4`, universe `0`), over the
same three children at that shape. -/
theorem thm1569EndpointLimit'_euclidean_of_children
    (hc : ∀ (n : ℕ) [NeZero n],
      Thm1560SmallScaleNashStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hL : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitLeftStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hR : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitRightStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569EndpointLimit'_of_children (hc n) (hL n) (hR n)

end RicciFlow.Bamler.Structure
