/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Averaging a metric over a circle action

Source: DG Stacks, *Gauge Theory · One endpoint too many*
(`gauge-theory/donaldson/boundary.html`, section "Cut out an invariant ball").

The page starts with any Riemannian metric `g` on `Z`, writes `R_θ` for the action of `e^{iθ}`,
and averages:
`g₀ = (1/2π) ∫₀^{2π} R_θ^* g dθ`.
It then says that "the integral is smooth and positive definite" and that "a shift in the
integration variable gives `R_φ^* g₀ = g₀`". Smoothness is not formalized here (see the last
paragraph); positivity is `average_pos`.

## Setting

We work in a trivialization of the tangent bundle: points form a type `X`, every tangent space
is the same real normed space `V`, and

* `act θ : X → X` is the action of `e^{iθ}`, with `act (θ + φ) = act θ ∘ act φ` and
  `act (θ + 2π) = act θ`;
* `D θ x : V →L[ℝ] V` is any family of linear maps, from `T_x` to `T_{act θ x}`, obeying the
  chain rule `D (θ + φ) x = D θ (act φ x) ∘ D φ x` and `D (θ + 2π) x = D θ x`. Nothing in the
  Lean ties `D` to `act` (`X` has no topology); identifying `D θ x` with the differential of
  `R_θ` at `x` is the caller's job, and the differential of a circle action obeys these laws;
* `g y : V →L[ℝ] V →L[ℝ] ℝ` is the metric at `y`.

The pullback is `(R_θ^* g)_x (v, w) = g_{act θ x} (D θ x v, D θ x w)`, and
`average act D g x v w = (2π)⁻¹ ∫₀^{2π} g_{act θ x}(D θ x v, D θ x w) dθ`
is `(g₀)_x (v, w)`.

At a fixed point `p` (`act θ p = p`) this is the linear statement on `K = T_p Z`:
`D θ p` is a representation of the circle and `g₀` at `p` is invariant; it is symmetric when
`g` is, and positive definite when moreover the integrand is continuous and `D 0 p = id`.

## Results

* `average_invariant`: `(R_φ^* g₀) = g₀`. Writing `F(θ) = g_{act θ x}(D θ x v, D θ x w)`, the
  chain rule turns the integrand of the pulled-back average into `F(θ + φ)`, and the integral
  of a `2π`-periodic function over a period does not change under a shift. No regularity
  hypothesis is used; note that for a non-integrable integrand Lean's interval integral is the
  junk value `0` on both sides, so the identity has meaning only for an integrable integrand.
* `average_symm`: `g₀` is symmetric when `g` is.
* `average_pos`: `g₀` is positive definite when `g` is, provided the integrand is continuous in
  `θ` and `act 0 = id`, `D 0 = id` at `x`.
* `average_add_left`, `average_smul_left`: `g₀` is linear in its first slot when
  `θ ↦ g_{act θ x}` and `θ ↦ D θ x` are continuous.

Not proved here: smoothness of `g₀` in `x`, the manifold setting itself (a single trivialization
is assumed), the equivariance of the exponential map, and the rest of the page.
-/

namespace RicciFlow.Gauge.CircleAverage

open intervalIntegral

/-- The circle average `(g₀)_x(v, w) = (2π)⁻¹ ∫₀^{2π} g_{act θ x}(D θ x v, D θ x w) dθ`. -/
noncomputable def average {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (act : ℝ → X → X) (D : ℝ → X → V →L[ℝ] V)
    (g : X → V →L[ℝ] V →L[ℝ] ℝ) (x : X) (v w : V) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g (act θ x) (D θ x v) (D θ x w)

/-- **The average is invariant: `R_φ^* g₀ = g₀`.** -/
theorem average_invariant :
    ∀ {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (act : ℝ → X → X) (D : ℝ → X → V →L[ℝ] V)
      (g : X → V →L[ℝ] V →L[ℝ] ℝ),
      (∀ θ φ x, act (θ + φ) x = act θ (act φ x)) →
      (∀ θ x, act (θ + 2 * Real.pi) x = act θ x) →
      (∀ θ φ x, D (θ + φ) x = (D θ (act φ x)).comp (D φ x)) →
      (∀ θ x, D (θ + 2 * Real.pi) x = D θ x) →
      ∀ (φ : ℝ) (x : X) (v w : V),
        RicciFlow.Gauge.CircleAverage.average act D g (act φ x) (D φ x v) (D φ x w) =
          RicciFlow.Gauge.CircleAverage.average act D g x v w := by
  intro X V _ _ act D g hact hactP hD hDP φ x v w
  unfold RicciFlow.Gauge.CircleAverage.average
  congr 1
  have key : ∀ θ, g (act θ (act φ x)) (D θ (act φ x) (D φ x v))
      (D θ (act φ x) (D φ x w)) =
      g (act (θ + φ) x) (D (θ + φ) x v) (D (θ + φ) x w) := by
    intro θ
    rw [hact, hD]
    rfl
  simp_rw [key]
  have hper : Function.Periodic (fun θ => g (act θ x) (D θ x v) (D θ x w)) (2 * Real.pi) := by
    intro θ
    simp only [hactP, hDP]
  rw [intervalIntegral.integral_comp_add_right (fun θ => g (act θ x) (D θ x v) (D θ x w)),
    zero_add, add_comm (2 * Real.pi) φ]
  have := hper.intervalIntegral_add_eq φ 0
  rw [zero_add] at this
  exact this

/-- **The average of a symmetric form is symmetric.** -/
theorem average_symm :
    ∀ {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (act : ℝ → X → X) (D : ℝ → X → V →L[ℝ] V)
      (g : X → V →L[ℝ] V →L[ℝ] ℝ),
      (∀ y u u', g y u u' = g y u' u) →
      ∀ (x : X) (v w : V),
        RicciFlow.Gauge.CircleAverage.average act D g x v w =
          RicciFlow.Gauge.CircleAverage.average act D g x w v := by
  intro X V _ _ act D g hg x v w
  unfold RicciFlow.Gauge.CircleAverage.average
  simp_rw [hg _ (D _ x v)]

/-- **The average of a positive definite form is positive definite.** The integrand is
nonnegative everywhere and equals `g_x(v, v) > 0` at `θ = 0`. -/
theorem average_pos :
    ∀ {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (act : ℝ → X → X) (D : ℝ → X → V →L[ℝ] V)
      (g : X → V →L[ℝ] V →L[ℝ] ℝ),
      (∀ y u, u ≠ 0 → 0 < g y u u) →
      ∀ (x : X) (v : V),
        act 0 x = x → D 0 x = ContinuousLinearMap.id ℝ V →
        Continuous (fun θ => g (act θ x) (D θ x v) (D θ x v)) →
        v ≠ 0 → 0 < RicciFlow.Gauge.CircleAverage.average act D g x v v := by
  intro X V _ _ act D g hg x v h0 hD0 hc hv
  unfold RicciFlow.Gauge.CircleAverage.average
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine mul_pos (inv_pos.mpr hpi) ?_
  have hnn : ∀ θ, 0 ≤ g (act θ x) (D θ x v) (D θ x v) := by
    intro θ
    by_cases hu : D θ x v = 0
    · rw [hu]; simp
    · exact (hg _ _ hu).le
  have h0' : 0 < g (act 0 x) (D 0 x v) (D 0 x v) := by
    rw [h0, hD0]
    exact hg x v hv
  exact intervalIntegral.integral_pos hpi hc.continuousOn (fun θ _ => hnn θ)
    ⟨0, ⟨le_refl 0, hpi.le⟩, h0'⟩

/-- **Additivity in the first slot**, for a continuous metric along the orbit and continuous
differentials. -/
theorem average_add_left :
    ∀ {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (act : ℝ → X → X) (D : ℝ → X → V →L[ℝ] V)
      (g : X → V →L[ℝ] V →L[ℝ] ℝ) (x : X),
      Continuous (fun θ => g (act θ x)) → Continuous (fun θ => D θ x) →
      ∀ v v' w : V,
        RicciFlow.Gauge.CircleAverage.average act D g x (v + v') w =
          RicciFlow.Gauge.CircleAverage.average act D g x v w +
          RicciFlow.Gauge.CircleAverage.average act D g x v' w := by
  intro X V _ _ act D g x hg hD v v' w
  unfold RicciFlow.Gauge.CircleAverage.average
  have hcont : ∀ u : V, Continuous (fun θ => g (act θ x) (D θ x u) (D θ x w)) := by
    intro u
    exact ((hg.clm_apply (hD.clm_apply continuous_const)).clm_apply
      (hD.clm_apply continuous_const))
  simp only [map_add, add_apply]
  rw [intervalIntegral.integral_add ((hcont v).intervalIntegrable _ _)
    ((hcont v').intervalIntegrable _ _), mul_add]

/-- **Homogeneity in the first slot.** No regularity hypothesis is used (a non-integrable
integrand gives the junk value `0` on both sides). -/
theorem average_smul_left :
    ∀ {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (act : ℝ → X → X) (D : ℝ → X → V →L[ℝ] V)
      (g : X → V →L[ℝ] V →L[ℝ] ℝ)
      (x : X) (c : ℝ) (v w : V),
      RicciFlow.Gauge.CircleAverage.average act D g x (c • v) w =
        c * RicciFlow.Gauge.CircleAverage.average act D g x v w := by
  intro X V _ _ act D g x c v w
  unfold RicciFlow.Gauge.CircleAverage.average
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  ring

end RicciFlow.Gauge.CircleAverage
