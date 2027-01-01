/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Monotone

/-! # Simon's corrected mass ratio: the completed square and the square-root squeeze

Source: Geometric Measure Theory, "Density at the critical exponent"
(`geometric-measure-theory/critical-density`, paragraphs `#roots`, `#theorem`, `#proof`,
`#upper`, `#energy`).

Let `μ` be the weight measure of a surface (a measure on a real inner product space `E`), let
`p` be a center, `t > 0` a radius, `B = B_t(p)` the **closed** ball, and let `H` be the
mean-curvature vector field, assumed square integrable on `B`. The page compares three
quantities, all normalized by the two-dimensional scale `t²`:

* the area ratio `A(t) = μ(B) / t²`;
* the energy `E(t) = (1/16) ∫_B |H|² dμ` (no `t`-weight: it is scale invariant);
* the mixed term `C(t) = (1 / (2t²)) ∫_B ⟨x - p, H⟩ dμ`;

and Simon's corrected ratio `F = A + C + E`, which the monotonicity identity makes
nondecreasing in `t` (that identity is **not proved here**; it is a hypothesis below).
We prove the analytic core that turns monotonicity of `F` into a density statement:

* (a) the completed square (`completedSquare_eq`): pointwise,
  `1/t² + ⟨x - p, H⟩/(2t²) + |H|²/16 = (t² - |x - p|²)/t⁴ + |t⁻²(x - p) + H/4|²`,
  so the integrand of `F` is nonnegative on `B` (`completedSquare_nonneg`);
* (b) the mixed term is controlled by Cauchy–Schwarz (`abs_integral_inner_le`):
  `|∫_B ⟨x - p, H⟩ dμ| ≤ t √μ(B) √(∫_B |H|²)`; dividing by `2t²` gives `|C| ≤ 2 √A √E`;
* (c) the square-root squeeze (`sqrt_squeeze`): from `|C| ≤ 2√A√E`,
  `(√A - √E)² ≤ F ≤ (√A + √E)²` and `|√A - √F| ≤ √E`;
* (d) the limit transfer (`exists_tendsto_ratio`): if `F` is nondecreasing and `E(t) → 0`
  as `t ↓ 0`, then `F` and `A` have the same limit `L ≥ 0`, and `√L ≤ √A(t) + √E(t)`;
* (e) the scale check (`sphere_energy_scale`): a round sphere of radius `ρ` has
  `E = (1/16)(2/ρ)²(4πρ²) = π`, independent of `ρ`.

Item (d) is why the hypothesis `E(t) → 0` matters. For a fixed measure with `H` locally
square integrable, continuity from above gives `E(t) → (1/16) ∫_{{p}} |H|² dμ` as `t ↓ 0`
(**not proved here**). This vanishes when `μ({p}) = 0`, which in the density theorem comes from
rectifiability in dimension two. Square integrability alone does not suffice: for `μ = δ_p` and
`H = 4`, `E(t) = 1` for every `t > 0` (outside the geometric theorem). A sequence of shrinking
spheres keeps `E = π`, and the conclusion is about one fixed measure only.
The squared form `|A - F| ≤ E` is false: `A = 4`, `E = 1`, `C = -4` gives `F = 1`.

Normalization. The page's density is `Θ = L / π` (two-dimensional, `ω₂ = π`); dividing by
`π` does not affect the statements. The case `H = 0` is the uncorrected monotone mass ratio,
treated in `RicciFlow.MeasureTheory.DensityMonotone` (`tendsto_massRatio_density`).
-/

namespace RicciFlow.MeasureTheory.SimonRatioSqueeze

open _root_.MeasureTheory Filter Topology Set

/-- **Completed square** (page `#upper`). For points `p, x` and a vector `H` of a real inner
product space and a radius `t`, the integrand `1/t² + ⟨x - p, H⟩/(2t²) + |H|²/16` of Simon's
corrected ratio equals `(t² - |x - p|²)/t⁴ + |t⁻²(x - p) + H/4|²`.
No hypothesis on `t` is needed: at `t = 0` both sides reduce to `|H|²/16` under Lean's
convention `1/0 = 0`. -/
theorem completedSquare_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x H : E) (t : ℝ) :
    1 / t ^ 2 + inner ℝ (x - p) H / (2 * t ^ 2) + ‖H‖ ^ 2 / 16 =
      (t ^ 2 - ‖x - p‖ ^ 2) / t ^ 4 + ‖(t ^ 2)⁻¹ • (x - p) + (1 / 4 : ℝ) • H‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t ^ 2)⁻¹),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
    ring
  · field_simp
    ring

/-- **The corrected integrand is nonnegative on the ball** (page `#upper`). If
`|x - p| ≤ t`, then `1/t² + ⟨x - p, H⟩/(2t²) + |H|²/16 ≥ 0`: in `completedSquare_eq` the
first term `(t² - |x - p|²)/t⁴` is nonnegative exactly because `x` lies in the closed ball of
radius `t` about `p`, and the second is a square. This is what lets the integrand be extended
by zero outside the ball in the Fatou argument. -/
theorem completedSquare_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p x : E} (H : E) {t : ℝ} (h : ‖x - p‖ ≤ t) :
    0 ≤ 1 / t ^ 2 + inner ℝ (x - p) H / (2 * t ^ 2) + ‖H‖ ^ 2 / 16 := by
  rw [completedSquare_eq p x H t]
  have h0 : 0 ≤ ‖x - p‖ := norm_nonneg _
  have h2 : ‖x - p‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h0 h 2
  exact add_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)

/-- **Cauchy–Schwarz bound on the mixed term** (page `#roots`). Let `B = B_t(p)` be the closed
ball, `μ(B) < ∞`, and let the vector field `H` be a.e. strongly measurable and square
integrable on `B`. Then
`|∫_B ⟨x - p, H x⟩ dμ| ≤ t · √μ(B) · √(∫_B |H|² dμ)`.
Pointwise `|⟨x - p, H x⟩| ≤ |x - p| |H x| ≤ t |H x|` on `B`; then
`∫_B |H| ≤ √μ(B) √(∫_B |H|²)` by Hölder with exponents `2, 2`, which uses `μ(B) < ∞`.
Dividing by `2t²` gives `|C| ≤ 2 √A √E` with `A = μ(B)/t²` and `E = (1/16) ∫_B |H|²`
(this consequence is derived in `checks/SimonRatioSqueezeChecks.lean`).
For `t < 0` the ball is empty and both sides vanish. -/
theorem abs_integral_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {p : E} {t : ℝ} {H : E → E}
    (hB : μ (Metric.closedBall p t) < ⊤)
    (hH : AEStronglyMeasurable H (μ.restrict (Metric.closedBall p t)))
    (hH2 : Integrable (fun x => ‖H x‖ ^ 2) (μ.restrict (Metric.closedBall p t))) :
    |∫ x in Metric.closedBall p t, inner ℝ (x - p) (H x) ∂μ| ≤
      t * Real.sqrt (μ.real (Metric.closedBall p t)) *
        Real.sqrt (∫ x in Metric.closedBall p t, ‖H x‖ ^ 2 ∂μ) := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [Metric.closedBall_eq_empty.2 ht]
  set B := Metric.closedBall p t with hBdef
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 hB.ne
  have hL2 : MemLp H 2 (μ.restrict B) := (memLp_two_iff_integrable_sq_norm hH).2 hH2
  have hnorm : Integrable (fun x => ‖H x‖) (μ.restrict B) := (hL2.integrable one_le_two).norm
  have h1 : |∫ x in B, inner ℝ (x - p) (H x) ∂μ| ≤ ∫ x in B, t * ‖H x‖ ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hnorm.const_mul t) ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    have hx' : ‖x - p‖ ≤ t := by rwa [hBdef, Metric.mem_closedBall, dist_eq_norm] at hx
    calc |inner ℝ (x - p) (H x)| ≤ ‖x - p‖ * ‖H x‖ := abs_real_inner_le_norm _ _
      _ ≤ t * ‖H x‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
  have h2 : ∫ x in B, ‖H x‖ ∂μ ≤
      Real.sqrt (μ.real B) * Real.sqrt (∫ x in B, ‖H x‖ ^ 2 ∂μ) := by
    have hg : MemLp (fun x => ‖H x‖) (ENNReal.ofReal 2) (μ.restrict B) := by
      rw [ENNReal.ofReal_ofNat]
      exact hL2.norm
    have hf : MemLp (fun _ : E => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict B) := memLp_const 1
    have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict B)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ => zero_le_one)
      (Eventually.of_forall fun x => norm_nonneg (H x)) hf hg
    simp only [one_mul, integral_const, smul_eq_mul, Real.rpow_two, one_pow, mul_one,
      measureReal_restrict_apply_univ, ← Real.sqrt_eq_rpow] at key
    exact key
  calc |∫ x in B, inner ℝ (x - p) (H x) ∂μ| ≤ ∫ x in B, t * ‖H x‖ ∂μ := h1
    _ = t * ∫ x in B, ‖H x‖ ∂μ := integral_const_mul t _
    _ ≤ t * (Real.sqrt (μ.real B) * Real.sqrt (∫ x in B, ‖H x‖ ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left h2 ht
    _ = _ := (mul_assoc _ _ _).symm

/-- **Square-root squeeze** (page `#roots`). Let `A, E ≥ 0` (area ratio and energy) and
`F = A + C + E` (corrected ratio) with the mixed term bounded by `|C| ≤ 2 √A √E`. Then
`(√A - √E)² ≤ F ≤ (√A + √E)²`, so `F ≥ 0`, and taking square roots `|√A - √F| ≤ √E`.
The hypotheses `A, E ≥ 0` are used to write `A = (√A)²` and `E = (√E)²`. The unsquared
comparison `|A - F| ≤ E` is false in general (`A = 4, E = 1, C = -4`). -/
theorem sqrt_squeeze {A C E F : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : F = A + C + E)
    (hC : |C| ≤ 2 * Real.sqrt A * Real.sqrt E) :
    (Real.sqrt A - Real.sqrt E) ^ 2 ≤ F ∧ F ≤ (Real.sqrt A + Real.sqrt E) ^ 2 ∧ 0 ≤ F ∧
      |Real.sqrt A - Real.sqrt F| ≤ Real.sqrt E := by
  have hA' := Real.sq_sqrt hA
  have hE' := Real.sq_sqrt hE
  have ha := Real.sqrt_nonneg A
  have he := Real.sqrt_nonneg E
  obtain ⟨hC1, hC2⟩ := abs_le.mp hC
  have hlo : (Real.sqrt A - Real.sqrt E) ^ 2 ≤ F := by nlinarith
  have hhi : F ≤ (Real.sqrt A + Real.sqrt E) ^ 2 := by nlinarith
  have hF0 : 0 ≤ F := (sq_nonneg _).trans hlo
  have hup : Real.sqrt F ≤ Real.sqrt A + Real.sqrt E := by
    have := Real.sqrt_le_sqrt hhi
    rwa [Real.sqrt_sq (by positivity)] at this
  have hdown : |Real.sqrt A - Real.sqrt E| ≤ Real.sqrt F := by
    have := Real.sqrt_le_sqrt hlo
    rwa [Real.sqrt_sq_eq_abs] at this
  refine ⟨hlo, hhi, hF0, abs_le.mpr ⟨by linarith, ?_⟩⟩
  linarith [le_abs_self (Real.sqrt A - Real.sqrt E)]

/-- **Limit transfer from the corrected ratio to the area ratio** (page `#theorem`). Let
`A, C, E, F : ℝ → ℝ` satisfy, for every radius `t ∈ (0, t₀)`, the hypotheses of
`sqrt_squeeze`: `A t ≥ 0`, `E t ≥ 0`, `F t = A t + C t + E t` and
`|C t| ≤ 2 √(A t) √(E t)`. Assume `F` is nondecreasing on `(0, t₀)` (Simon's monotonicity,
**not proved here**) and `E t → 0` as `t ↓ 0`. Then there is `L ≥ 0` with `F t → L` and
`A t → L` as `t ↓ 0`, and `√L ≤ √(A t) + √(E t)` for every `t ∈ (0, t₀)`.
Monotonicity and `F ≥ 0` (from the squeeze) give `F → L = inf F`; the squeeze
`|√A - √F| ≤ √E` and `E → 0` give `√A → √L`, hence `A → L` since `A ≥ 0`; and
`L ≤ F t ≤ (√A + √E)²` gives the explicit bound. With `L = π Θ` this is the page's
`√(πΘ) ≤ √μ(B_t)/t + √E(t)`. -/
theorem exists_tendsto_ratio {A C E F : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hA : ∀ t ∈ Ioo 0 t₀, 0 ≤ A t) (hE : ∀ t ∈ Ioo 0 t₀, 0 ≤ E t)
    (hF : ∀ t ∈ Ioo 0 t₀, F t = A t + C t + E t)
    (hC : ∀ t ∈ Ioo 0 t₀, |C t| ≤ 2 * Real.sqrt (A t) * Real.sqrt (E t))
    (hmono : MonotoneOn F (Ioo 0 t₀)) (hE0 : Tendsto E (𝓝[>] 0) (𝓝 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto F (𝓝[>] 0) (𝓝 L) ∧ Tendsto A (𝓝[>] 0) (𝓝 L) ∧
      ∀ t ∈ Ioo 0 t₀, Real.sqrt L ≤ Real.sqrt (A t) + Real.sqrt (E t) := by
  have sq := fun t (ht : t ∈ Ioo 0 t₀) => sqrt_squeeze (hA t ht) (hE t ht) (hF t ht) (hC t ht)
  have hne : (Ioo (0 : ℝ) t₀).Nonempty := nonempty_Ioo.2 ht₀
  have hbdd : BddBelow (F '' Ioo 0 t₀) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact (sq t ht).2.2.1⟩
  set L := sInf (F '' Ioo 0 t₀) with hLdef
  have hFt : Tendsto F (𝓝[>] 0) (𝓝 L) := hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
  have hL0 : 0 ≤ L := le_csInf (hne.image _) (by
    rintro _ ⟨t, ht, rfl⟩
    exact (sq t ht).2.2.1)
  have hLF : ∀ t ∈ Ioo 0 t₀, L ≤ F t := fun t ht => csInf_le hbdd (mem_image_of_mem _ ht)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 t₀ := Ioo_mem_nhdsGT ht₀
  have hsF : Tendsto (fun t => Real.sqrt (F t)) (𝓝[>] 0) (𝓝 (Real.sqrt L)) :=
    (Real.continuous_sqrt.tendsto L).comp hFt
  have hsE : Tendsto (fun t => Real.sqrt (E t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hE0
    rw [Real.sqrt_zero] at h
    exact h
  have hsA : Tendsto (fun t => Real.sqrt (A t)) (𝓝[>] 0) (𝓝 (Real.sqrt L)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsF.sub hsE)
      (by simpa using hsF.add hsE) ?_ ?_
    · filter_upwards [hev] with t ht
      linarith [(abs_le.mp (sq t ht).2.2.2).1]
    · filter_upwards [hev] with t ht
      linarith [(abs_le.mp (sq t ht).2.2.2).2]
  refine ⟨L, hL0, hFt, ?_, fun t ht => ?_⟩
  · have h2 := hsA.pow 2
    rw [Real.sq_sqrt hL0] at h2
    refine h2.congr' ?_
    filter_upwards [hev] with t ht
    exact Real.sq_sqrt (hA t ht)
  · calc Real.sqrt L ≤ Real.sqrt (F t) := Real.sqrt_le_sqrt (hLF t ht)
      _ ≤ Real.sqrt ((Real.sqrt (A t) + Real.sqrt (E t)) ^ 2) := Real.sqrt_le_sqrt (sq t ht).2.1
      _ = Real.sqrt (A t) + Real.sqrt (E t) := Real.sqrt_sq (by positivity)

/-- **Scale check for the energy** (page `#energy`). A round sphere of radius `ρ > 0` has mean
curvature `|H| = 2/ρ` and area `4πρ²`, so its energy `(1/16) |H|² · area` equals `π` for every
radius. (Only the arithmetic is checked here; the curvature and area of the sphere are
inputs.) This is why shrinking spheres do not have `E → 0`. -/
theorem sphere_energy_scale {ρ : ℝ} (hρ : 0 < ρ) :
    1 / 16 * (2 / ρ) ^ 2 * (4 * Real.pi * ρ ^ 2) = Real.pi := by
  field_simp
  ring

end RicciFlow.MeasureTheory.SimonRatioSqueeze
