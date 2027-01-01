/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.MixedTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RadialTransport

/-! # Exponential recovery of a rotation field from the mixed strain

This is the zeroth-order estimate in Proposition "Exponential Ricci isotropy". The tested
strain, the radial derivative, and the prescribed asymptotic value belong to the same
vector field. The angular ellipticity constant is measured in the coordinate norm.
-/

noncomputable section
open Manifold Filter Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.PDE.DeTurck

namespace BryantBlueprint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "P" => ℝ × F
local notation "Iₚ" => 𝓘(ℝ, P)

omit [FiniteDimensional ℝ F] in
/-- Exact radial derivative of the angular component of a smooth coordinate vector field. -/
theorem hasDerivAt_angular_component
    (W : Cₛ^∞⟮Iₚ; P, (TangentSpace Iₚ : P → Type _)⟯) (s : ℝ) (θ : F) :
    HasDerivAt (fun r => ((W (r, θ) : P)).2)
      ((fderiv ℝ (W : P → P) (s, θ) (1, 0)).2) s := by
  have hW : ContDiffAt ℝ ∞ (W : P → P) (s, θ) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (V := (W : ∀ x, TangentSpace Iₚ x))).mp
      W.contMDiff.contMDiffAt
  have hline : HasDerivAt (fun r : ℝ => (r, θ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s θ)
  exact (hW.differentiableAt (by simp)).hasFDerivAt.snd.comp_hasDerivAt s hline

/-- The derivative of the angular component is bounded by the two mixed-strain terms
divided by a lower bound on the angular metric. -/
theorem angular_derivative_le_of_mixed_strain (g : SmoothRiemannianMetric Iₚ P)
    (W : Cₛ^∞⟮Iₚ; P, (TangentSpace Iₚ : P → Type _)⟯) (x : P) {μ H V : ℝ}
    (hμ : 0 < μ) (horth : ∀ᶠ p in 𝓝 x, ∀ u : F, g.inner p (1, 0) (0, u) = 0)
    (hell : ∀ z : F, μ * ‖z‖ ^ 2 ≤ g.inner x (0, z) (0, z))
    (hstrain : ∀ z : F, |lieDerivMetric g W x (1, 0) (0, z)| ≤ H * ‖z‖)
    (hrad : ∀ z : F, |g.inner x (1, 0) (1, 0) * (fderiv ℝ (W : P → P) x (0, z)).1| ≤ V * ‖z‖)
    (hHV : 0 ≤ H + V) :
    ‖(fderiv ℝ (W : P → P) x (1, 0)).2‖ ≤ (H + V) / μ := by
  let d := (fderiv ℝ (W : P → P) x (1, 0)).2
  by_cases hd : d = 0
  · change ‖d‖ ≤ _
    simpa [hd] using div_nonneg hHV hμ.le
  have h := lieDerivMetric_mixed_of_orthogonal g W x d horth
  have hlo := hell d
  have hhi := (abs_le.mp (hstrain d)).2
  have hvlo := (abs_le.mp (hrad d)).1
  change _ = g.inner x (0, d) (0, d) + _ at h
  change ‖d‖ ≤ _
  apply (le_div_iff₀ hμ).2
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hd)).mp
  nlinarith only [hlo, hhi, hvlo, h]

omit [FiniteDimensional ℝ F] in
/-- Orthogonal projection to the angular factor decreases the quadratic energy of a
block-diagonal metric, even when the coordinate product uses the max norm. -/
theorem angular_energy_le_full (g : SmoothRiemannianMetric Iₚ P) (x y : P)
    (horth : ∀ u : F, g.inner x (1, 0) (0, u) = 0) :
    g.inner x (0, y.2) (0, y.2) ≤ g.inner x y y := by
  let B : P →L[ℝ] P →L[ℝ] ℝ := g.inner x
  let e : P := (1, 0)
  let v : P := (0, y.2)
  have h₁ : B e v = 0 := horth _
  have h₂ : B v e = 0 := (g.symm x v e).trans h₁
  have hsplit : y = y.1 • e + v := by ext <;> simp [e, v]
  have hpos : 0 ≤ B e e := (g.pos x e (by
    intro h
    have := congrArg Prod.fst (show e = (0 : P) from h)
    simp [e] at this)).le
  change B v v ≤ B y y
  conv_rhs => rw [hsplit]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h₁, h₂,
    mul_zero, add_zero, zero_add, le_add_iff_nonneg_left]
  rw [← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) hpos

omit [FiniteDimensional ℝ F] in
/-- A bounded error in the soliton metric tends to zero in the angular coordinate norm
when the angular quadratic form grows at least linearly in the potential. -/
theorem angular_tendsto_of_bounded_metric_error (g : SmoothRiemannianMetric Iₚ P)
    (W : P → P) (θ A : F) {μ K : ℝ} (hμ : 0 < μ)
    (horth : ∀ᶠ s in atTop, ∀ z : F, g.inner (s, θ) (1, 0) (0, z) = 0)
    (hell : ∀ᶠ s in atTop, ∀ z : F, μ * s * ‖z‖ ^ 2 ≤ g.inner (s, θ) (0, z) (0, z))
    (hbound : ∀ᶠ s in atTop, g.inner (s, θ) (W (s, θ) - (0, A)) (W (s, θ) - (0, A)) ≤ K) :
    Tendsto (fun s => (W (s, θ)).2) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hμε : 0 < μ * ε ^ 2 := mul_pos hμ (sq_pos_of_pos hε)
  filter_upwards [horth, hell, hbound, eventually_gt_atTop (K / (μ * ε ^ 2)),
    eventually_gt_atTop (0 : ℝ)] with s ho he hb hs hspos
  let v := W (s, θ) - (0, A)
  have hlow : μ * s * ‖v.2‖ ^ 2 ≤ K :=
    ((he v.2).trans (angular_energy_le_full g (s, θ) v ho)).trans hb
  have hlarge : K < μ * s * ε ^ 2 := by
    calc
      K < s * (μ * ε ^ 2) := (div_lt_iff₀ hμε).mp hs
      _ = _ := by ring
  have hsq := (mul_lt_mul_iff_right₀ (mul_pos hμ hspos)).mp (hlow.trans_lt hlarge)
  rw [dist_eq_norm]
  change ‖v.2‖ < ε
  nlinarith only [hsq, hε, norm_nonneg v.2]

/-- Along every angular ray, mixed strain, radial tangency and a prescribed limiting
rotation give an exponential estimate with constants independent of the angular point. -/
theorem angular_error_le_exp_of_mixed_strain (g : SmoothRiemannianMetric Iₚ P)
    (W : Cₛ^∞⟮Iₚ; P, (TangentSpace Iₚ : P → Type _)⟯) (s : ℝ) (θ A : F)
    {μ H V b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hHV : 0 ≤ H + V)
    (hlim : Tendsto (fun r => ((W (r, θ) : P)).2) atTop (𝓝 A))
    (horth : ∀ r ≥ s, ∀ᶠ p in 𝓝 (r, θ), ∀ u : F, g.inner p (1, 0) (0, u) = 0)
    (hell : ∀ r ≥ s, ∀ z : F, μ * ‖z‖ ^ 2 ≤ g.inner (r, θ) (0, z) (0, z))
    (hstrain : ∀ r ≥ s, ∀ z : F, |lieDerivMetric g W (r, θ) (1, 0) (0, z)| ≤
      H * Real.exp (-b * r) * ‖z‖)
    (hrad : ∀ r ≥ s, ∀ z : F, |g.inner (r, θ) (1, 0) (1, 0) *
      (fderiv ℝ (W : P → P) (r, θ) (0, z)).1| ≤ V * Real.exp (-b * r) * ‖z‖) :
    ‖(W (s, θ) : P).2 - A‖ ≤ (H + V) / μ / b * Real.exp (-b * s) := by
  apply norm_sub_limit_le_exp_of_deriv_bound (div_nonneg hHV hμ.le) hb hlim
    (fun r _ => hasDerivAt_angular_component W r θ)
  intro r hr
  have hn := mul_nonneg hHV (Real.exp_nonneg (-b * r))
  rw [add_mul] at hn
  exact (angular_derivative_le_of_mixed_strain g W (r, θ) hμ (horth r hr) (hell r hr)
    (hstrain r hr) (hrad r hr) hn).trans_eq (by ring)

end BryantBlueprint
