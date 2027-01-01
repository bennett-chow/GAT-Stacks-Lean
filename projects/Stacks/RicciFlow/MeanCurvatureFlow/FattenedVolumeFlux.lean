/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Elementary steps for the volume of a fattened surface

Source: Differential Geometry Stacks Project, Mean Curvature Flow, Singularities,
"The volume of a fattened surface" (`mean-curvature-flow/singularities/fattening/volume.html`).
That page describes itself as an AI-assisted written deduction under review. This file checks
some of its elementary steps. It does not prove the volume law
`V(b) - V(a) = ∫ₐᵇ (J_A + J_B) dt` or the spacetime volume estimate themselves (not proved here).

What is proved:

* `indicator_phase` (#law): if two sets `A`, `B` cover the space and `M = A ∩ B`, then
  `1_M = 1_A + 1_B - 1` pointwise, with real-valued indicators.
* `sInf_notMem_of_isOpen` (#continuous): an open subset of `ℝ` that is bounded below does not
  contain its infimum. Applied to the open set of fattening times, the first time is not fat.
* `graph_patch_hasDerivAt` (#local): for a continuous `ψ` that does not depend on time and a
  height `f` with derivative `f'` at `t`, `d/dt ∫_c^{f(t)} ψ = ψ(f t) f'`. The page's version
  with a time-dependent `ψ` (extra term `∫ ∂_t ψ`) is not proved here.
* `graph_normal_norm`, `graph_normal_speed` (#local): for a graph `z = f(y)` over the plane with
  gradient `Df = (a, b)`, put `w = √(1 + a² + b²)`. The vector `n = w⁻¹ (-a, -b, 1)` has length one,
  and a vertical velocity `(0, 0, v)` has normal component `⟪(0, 0, v), n⟫ = v / w`.
* `center_replacement`, `scale_sq_le`, `gaussian_center_cost` (#bound): if `‖x - y‖ ≤ δ` then
  `‖z - y‖² / 2 - δ² ≤ ‖z - x‖²`, and `max(‖z - x‖², σ) ≤ 3 (δ² + ‖z - y‖²)` when `σ ≤ 3δ²`.
  If also `δ² < σ`, then `exp(-‖z - x‖² / (4σ)) ≤ e^{1/4} exp(-‖z - y‖² / (24 δ²))`.
* `one_add_mul_exp_le` (#bound): `(1 + p) e^{-p/48} ≤ 48 e^{-47/48}` for every real `p`.
  (Equality at `p = 47` is a direct evaluation, not stated here.)
* `inverse_square_gaussian` (#bound): for `δ > 0` and `r > 0` with `r² ≤ max(‖z - x‖², σ)`,
  `σ ≤ 3δ²` and `‖x - y‖ ≤ δ`,
  `δ⁻² exp(-‖z - y‖² / (24δ²)) ≤ 144 e^{-47/48} r⁻² exp(-‖z - y‖² / (48δ²))`.
  The constant is `3 · 48 e^{-47/48} ≈ 54.09`. We use positive scales for ordinary
  reciprocals. The bound can fail at `r = 0`: with `x = y = z = 0`, `δ = 1`, `σ = 2` and `r = 0`
  the upper bounds hold, but Lean's real inverse `0⁻¹ = 0` turns the inequality into `1 ≤ 0`.
  So this covers the positive-scale step only.
  Where `r` can vanish, at a singular point, the spacetime estimate needs a separate argument
  that `r > 0` almost everywhere, or an extended-valued convention (not proved here).
* `gaussian_volume` (#bound): `∫_{ℝ³} exp(-‖z - y‖² / (48δ²)) dy = (48π)^{3/2} δ³` for `δ > 0`.
* `sphere_flux` (#example): `(-2/R) · 4πR² = -8πR`, the opposite normal gives `+8πR`, and the
  two fluxes add to zero.
* `integral_abs_le_sqrt_mul_sqrt` (#cauchy): for a finite measure `μ` (area times time) and
  `H ∈ L²(μ)`, if `μ(total) ≤ T m₀` and `∫ H² dμ = m₀ - m₁`, then
  `∫ |H| dμ ≤ √(T m₀) √(m₀ - m₁)`. The reduction from `∫ |J_C| dt` to `∫ |H| dμ` and the area
  identities giving the two hypotheses are not proved here.
* `ball_volume_le_bounds` (#cauchy): if `V(a) = 0`, `V(b) ≥ 4πR³/3` and
  `|V(b) - V(a)| ≤ I_A + I_B`, then `4πR³/3 ≤ I_A + I_B`.
-/

namespace RicciFlow.MeanCurvatureFlow.FattenedVolumeFlux

open MeasureTheory

/-- The phase identity of #law. If `A ∪ B` is everything and `M = A ∩ B`, then the real
indicator of `M` equals `1_A + 1_B - 1` at every point. The covering hypothesis is what makes the
sign between the two boundary terms a plus: without it the right side can be `-1`. -/
theorem indicator_phase {X : Type*} {A B M : Set X} (hcov : A ∪ B = Set.univ)
    (hM : A ∩ B = M) (x : X) :
    M.indicator (1 : X → ℝ) x = A.indicator (1 : X → ℝ) x + B.indicator (1 : X → ℝ) x - 1 := by
  subst hM
  have hx : x ∈ A ∪ B := hcov ▸ Set.mem_univ x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B
  · rw [Set.indicator_of_mem (show x ∈ A ∩ B from ⟨ha, hb⟩), Set.indicator_of_mem ha,
      Set.indicator_of_mem hb]
    norm_num
  · rw [Set.indicator_of_notMem (fun h => hb h.2), Set.indicator_of_mem ha,
      Set.indicator_of_notMem hb]
    norm_num
  · rw [Set.indicator_of_notMem (fun h => ha h.1), Set.indicator_of_notMem ha,
      Set.indicator_of_mem hb]
    norm_num
  · exact (hx.elim ha hb).elim

/-- An open set of reals that is bounded below does not contain its infimum: a ball about the
infimum inside the set would contain smaller points. Applied to the set `F` of fattening times
(#continuous), once `F` is known to be open (not proved here), the first fattening time is not
itself fat. -/
theorem sInf_notMem_of_isOpen {F : Set ℝ} (hF : IsOpen F) (hbdd : BddBelow F) : sInf F ∉ F := by
  intro hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF _ hs
  have hmem : sInf F - ε / 2 ∈ F := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have := csInf_le hbdd hmem
  linarith

/-- The graph-patch boundary term of #local, for a test function `ψ` that does not depend on
time. If the height `f` has derivative `f'` at `t` and `ψ` is continuous, then
`s ↦ ∫_c^{f s} ψ` has derivative `ψ (f t) * f'` at `t` (fundamental theorem of calculus and the
chain rule). -/
theorem graph_patch_hasDerivAt {ψ f : ℝ → ℝ} {f' t : ℝ} (c : ℝ) (hψ : Continuous ψ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ∫ z in c..f s, ψ z) (ψ (f t) * f') t :=
  (hψ.integral_hasStrictDerivAt c (f t)).hasDerivAt.comp t hf

/-- The normal of a graph (#local). For a graph `z = f(y)` over the plane whose gradient at a
point is `(a, b)`, put `w = √(1 + a² + b²)`. Then `w⁻¹ (-a, -b, 1)` is a unit vector in `ℝ³`. -/
theorem graph_normal_norm (a b : ℝ) :
    ‖(Real.sqrt (1 + a ^ 2 + b ^ 2))⁻¹ • (!₂[-a, -b, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hw : 0 < Real.sqrt (1 + a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : ∑ i, ‖(!₂[-a, -b, 1] : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2 = 1 + a ^ 2 + b ^ 2 := by
    simp [Fin.sum_univ_three]
    ring
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw, EuclideanSpace.norm_eq, hs]
  exact inv_mul_cancel₀ hw.ne'

/-- The normal speed of a graph (#local). A point of the graph `z = f(y, t)` moves with the
vertical velocity `(0, 0, v)`, `v = f_t`. Its component along the unit normal
`w⁻¹ (-a, -b, 1)`, `w = √(1 + a² + b²)`, is `v / w`. -/
theorem graph_normal_speed (a b v : ℝ) :
    inner ℝ (!₂[0, 0, v] : EuclideanSpace ℝ (Fin 3))
        ((Real.sqrt (1 + a ^ 2 + b ^ 2))⁻¹ • (!₂[-a, -b, 1] : EuclideanSpace ℝ (Fin 3))) =
      v / Real.sqrt (1 + a ^ 2 + b ^ 2) := by
  rw [inner_smul_right, PiLp.inner_apply]
  simp [Fin.sum_univ_three, div_eq_inv_mul]

/-- Center replacement (#bound). If `‖x - y‖ ≤ δ`, then `‖z - y‖² / 2 - δ² ≤ ‖z - x‖²`. This uses
only the triangle inequality and `(u + v)² ≤ 2u² + 2v²`. -/
theorem center_replacement {E : Type*} [SeminormedAddCommGroup E] {x y z : E} {δ : ℝ}
    (hxy : ‖x - y‖ ≤ δ) : ‖z - y‖ ^ 2 / 2 - δ ^ 2 ≤ ‖z - x‖ ^ 2 := by
  have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := by
    calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
  have h1 : ‖z - y‖ ^ 2 ≤ (‖z - x‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : ‖x - y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  nlinarith [sq_nonneg (‖z - x‖ - ‖x - y‖)]

/-- The scale bound of #bound. If `‖x - y‖ ≤ δ` and `σ ≤ 3δ²` (here `σ = s - u`), then
`max(‖z - x‖², σ) ≤ 3 (δ² + ‖z - y‖²)`. The page bounds the squared local scale `r(z, u)²` by
this maximum. -/
theorem scale_sq_le {E : Type*} [SeminormedAddCommGroup E] {x y z : E} {δ σ : ℝ}
    (hxy : ‖x - y‖ ≤ δ) (hσ : σ ≤ 3 * δ ^ 2) :
    max (‖z - x‖ ^ 2) σ ≤ 3 * (δ ^ 2 + ‖z - y‖ ^ 2) := by
  have hyx : ‖y - x‖ ≤ δ := by rwa [norm_sub_rev]
  have h0 : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
  have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
    calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
  have h1 : ‖z - x‖ ^ 2 ≤ (‖z - y‖ + ‖y - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : ‖y - x‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx 2
  refine max_le ?_ (by linarith)
  nlinarith [sq_nonneg (‖z - y‖ - ‖y - x‖)]

/-- The Gaussian cost of moving the center (#bound). If `‖x - y‖ ≤ δ` and `δ² < σ ≤ 3δ²`, then
`exp(-‖z - x‖² / (4σ)) ≤ e^{1/4} exp(-‖z - y‖² / (24δ²))`. The `e^{1/4}` comes from
`δ² / (4σ) ≤ 1/4` (uses `δ² < σ`); the `24 = 4 · 3 · 2` from `‖z - y‖² / 2` in
`center_replacement` and `4σ ≤ 12δ²` (uses `σ ≤ 3δ²`). -/
theorem gaussian_center_cost {E : Type*} [SeminormedAddCommGroup E] {x y z : E} {δ σ : ℝ}
    (hxy : ‖x - y‖ ≤ δ) (hlo : δ ^ 2 < σ) (hhi : σ ≤ 3 * δ ^ 2) :
    Real.exp (-‖z - x‖ ^ 2 / (4 * σ)) ≤
      Real.exp (1 / 4) * Real.exp (-‖z - y‖ ^ 2 / (24 * δ ^ 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc := center_replacement (z := z) hxy
  have hσ : 0 < σ := lt_of_le_of_lt (sq_nonneg δ) hlo
  have hδ : 0 < δ ^ 2 := by linarith
  have hB : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
  have e1 : -‖z - x‖ ^ 2 / (4 * σ) ≤ -(‖z - y‖ ^ 2 / 2 - δ ^ 2) / (4 * σ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : δ ^ 2 / (4 * σ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e3 : ‖z - y‖ ^ 2 / (24 * δ ^ 2) ≤ ‖z - y‖ ^ 2 / (8 * σ) :=
    div_le_div_of_nonneg_left hB (by positivity) (by linarith)
  have e4 : -(‖z - y‖ ^ 2 / 2 - δ ^ 2) / (4 * σ) =
      -(‖z - y‖ ^ 2 / (8 * σ)) + δ ^ 2 / (4 * σ) := by
    field_simp
    ring
  have e5 : -‖z - y‖ ^ 2 / (24 * δ ^ 2) = -(‖z - y‖ ^ 2 / (24 * δ ^ 2)) := neg_div _ _
  linarith

/-- The bounded factor of #bound: `(1 + p) e^{-p/48} ≤ 48 e^{-47/48}` for every real `p`.
Proof: `e^{q} ≥ 1 + q` with `q = p/48 - 47/48`. -/
theorem one_add_mul_exp_le (p : ℝ) : (1 + p) * Real.exp (-p / 48) ≤ 48 * Real.exp (-47 / 48) := by
  have h := Real.add_one_le_exp (p / 48 - 47 / 48)
  have hpos := Real.exp_pos (-p / 48)
  calc (1 + p) * Real.exp (-p / 48)
      = 48 * ((p / 48 - 47 / 48) + 1) * Real.exp (-p / 48) := by ring
    _ ≤ 48 * Real.exp (p / 48 - 47 / 48) * Real.exp (-p / 48) := by gcongr
    _ = 48 * Real.exp (-47 / 48) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The inverse-square comparison of #bound. Let `δ > 0`, `‖x - y‖ ≤ δ`, `σ ≤ 3δ²`, and let
`r > 0` satisfy `r² ≤ max(‖z - x‖², σ)` (the page's bound for the local scale `r(z, u)`). Then
`δ⁻² exp(-‖z - y‖² / (24δ²)) ≤ 144 e^{-47/48} r⁻² exp(-‖z - y‖² / (48δ²))`.
With `p = ‖z - y‖² / δ²`, `scale_sq_le` gives `r² ≤ 3δ² (1 + p)` and `one_add_mul_exp_le`
bounds `3 (1 + p) e^{-p/48}` by `144 e^{-47/48}`. -/
theorem inverse_square_gaussian {E : Type*} [SeminormedAddCommGroup E] {x y z : E} {δ σ r : ℝ}
    (hδ : 0 < δ) (hxy : ‖x - y‖ ≤ δ) (hσ : σ ≤ 3 * δ ^ 2) (hr : 0 < r)
    (hrm : r ^ 2 ≤ max (‖z - x‖ ^ 2) σ) :
    (δ ^ 2)⁻¹ * Real.exp (-‖z - y‖ ^ 2 / (24 * δ ^ 2)) ≤
      144 * Real.exp (-47 / 48) * (r ^ 2)⁻¹ * Real.exp (-‖z - y‖ ^ 2 / (48 * δ ^ 2)) := by
  set B := ‖z - y‖ ^ 2 with hBdef
  set E' := Real.exp (-B / (48 * δ ^ 2)) with hE'
  set K := Real.exp (-47 / 48) with hK
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hEpos : 0 < E' := Real.exp_pos _
  have hrB : r ^ 2 ≤ 3 * (δ ^ 2 + B) := hrm.trans (scale_sq_le hxy hσ)
  have hd : (1 + B / δ ^ 2) * E' ≤ 48 * K := by
    rw [hE', show -B / (48 * δ ^ 2) = -(B / δ ^ 2) / 48 by ring]
    exact one_add_mul_exp_le _
  have key : r ^ 2 * E' ≤ 144 * K * δ ^ 2 := by
    calc r ^ 2 * E' ≤ 3 * (δ ^ 2 + B) * E' := mul_le_mul_of_nonneg_right hrB hEpos.le
      _ = 3 * δ ^ 2 * ((1 + B / δ ^ 2) * E') := by field_simp
      _ ≤ 3 * δ ^ 2 * (48 * K) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 144 * K * δ ^ 2 := by ring
  have hsq : Real.exp (-B / (24 * δ ^ 2)) = E' * E' := by
    rw [hE', ← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  calc (δ ^ 2)⁻¹ * (E' * E') = (δ ^ 2)⁻¹ * (r ^ 2)⁻¹ * (r ^ 2 * E') * E' := by
        field_simp
    _ ≤ (δ ^ 2)⁻¹ * (r ^ 2)⁻¹ * (144 * K * δ ^ 2) * E' := by gcongr
    _ = 144 * K * (r ^ 2)⁻¹ * E' := by
        field_simp

/-- The Gaussian volume of #bound: for `δ > 0` and any center `z ∈ ℝ³`,
`∫_{ℝ³} exp(-‖z - y‖² / (48δ²)) dy = (48π)^{3/2} δ³`. On the page the power `δ³` absorbs the
`δ⁻²` size of the cutoff's time derivative in #proof (that use is not proved here).
Uses Mathlib's Gaussian integral `GaussianFourier.integral_rexp_neg_mul_sq_norm` and
translation invariance of Lebesgue measure. -/
theorem gaussian_volume (z : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hδ : 0 < δ) :
    (∫ y : EuclideanSpace ℝ (Fin 3), Real.exp (-‖z - y‖ ^ 2 / (48 * δ ^ 2))) =
      (48 * Real.pi) ^ (3 / 2 : ℝ) * δ ^ 3 := by
  have hb : 0 < 1 / (48 * δ ^ 2) := by positivity
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (-‖z - y‖ ^ 2 / (48 * δ ^ 2))) =
      fun y => (fun v : EuclideanSpace ℝ (Fin 3) =>
        Real.exp (-(1 / (48 * δ ^ 2)) * ‖v‖ ^ 2)) (y - z) := by
    funext y
    rw [norm_sub_rev]
    congr 1
    ring
  rw [hfun, integral_sub_right_eq_self (fun v : EuclideanSpace ℝ (Fin 3) =>
    Real.exp (-(1 / (48 * δ ^ 2)) * ‖v‖ ^ 2)) z, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    finrank_euclideanSpace_fin]
  have h1 : Real.pi / (1 / (48 * δ ^ 2)) = 48 * Real.pi * δ ^ 2 := by
    field_simp
  have h2 : (δ ^ 2) ^ (3 / 2 : ℝ) = δ ^ 3 := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
    norm_num
  rw [h1, Real.mul_rpow (by positivity) (by positivity), ← h2]
  norm_num

/-- The shrinking sphere of #example. A round sphere of radius `R` has outward normal speed
`-2/R` for the ball and area `4πR²`, so the ball's flux is `-8πR`; the closed exterior has the
opposite normal and flux `+8πR`; the two add to zero. -/
theorem sphere_flux {R : ℝ} (hR : R ≠ 0) :
    -2 / R * (4 * Real.pi * R ^ 2) = -(8 * Real.pi * R) ∧
      2 / R * (4 * Real.pi * R ^ 2) = 8 * Real.pi * R ∧
        -2 / R * (4 * Real.pi * R ^ 2) + 2 / R * (4 * Real.pi * R ^ 2) = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · rw [div_mul_eq_mul_div, div_eq_iff hR]
    ring
  · rw [div_mul_eq_mul_div, div_eq_iff hR]
    ring

/-- The Cauchy–Schwarz step of #cauchy, for a general finite measure `μ` (on the page, area on
the slices times `dt` over `[a, b]`). If `H ∈ L²(μ)`, the total mass satisfies
`μ(total) ≤ T m₀` (on the page `T = b - a`, `m₀ = m_W(a)`, since area does not increase) and
`∫ H² dμ = m₀ - m₁` (the area loss), then `∫ |H| dμ ≤ √(T m₀) √(m₀ - m₁)`. -/
theorem integral_abs_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {H : α → ℝ} {T m₀ m₁ : ℝ} (hH : MemLp H 2 μ)
    (hμ : μ.real Set.univ ≤ T * m₀) (hloss : (∫ a, H a ^ 2 ∂μ) = m₀ - m₁) :
    (∫ a, |H a| ∂μ) ≤ Real.sqrt (T * m₀) * Real.sqrt (m₀ - m₁) := by
  have h1 : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h2 : MemLp (fun a => |H a|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact hH.abs
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun a => abs_nonneg (H a)) h1 h2
  simp only [one_mul, Real.rpow_two, sq_abs, integral_const, smul_eq_mul, one_pow,
    mul_one, hloss, ← Real.sqrt_eq_rpow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hμ) (Real.sqrt_nonneg _))

/-- The fat-ball consequence of #cauchy. If `V(a) = 0`, the slice at `b` contains a ball of
radius `R` (so `V(b) ≥ 4πR³/3`), and `|V(b) - V(a)| ≤ I_A + I_B`, then `4πR³/3 ≤ I_A + I_B`. -/
theorem ball_volume_le_bounds {Va Vb Ia Ib R : ℝ} (ha : Va = 0)
    (hball : 4 * Real.pi * R ^ 3 / 3 ≤ Vb) (hchange : |Vb - Va| ≤ Ia + Ib) :
    4 * Real.pi * R ^ 3 / 3 ≤ Ia + Ib := by
  have := le_abs_self (Vb - Va)
  linarith

end RicciFlow.MeanCurvatureFlow.FattenedVolumeFlux
